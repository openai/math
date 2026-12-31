module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.AlgebraOfAccessibleFields
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.SynthMotion
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score


open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.PotentialSynthesis.Scene

open Analysis.AsymptoticField Set
open scoped ContDiff FastVector

section

/-! ## Definitions -/

variable (s : Scene)

abbrev Paths := ∀ i, s.J i → Motion

/-- A forward map with spatial bounds for displacement. -/
def Light (F : s.Fields) : Prop :=
  s.Spatial (fun i j x => F i j x - x)

/-- A map usable underneath a performance. At chain prefixes these are
realized exactly, so there is no error accumulation even for long chains.
We will only need a light **left** inverse (the actual maps are bijective). -/
structure BaseMap (F : s.Fields) : Prop where
  light : s.Light F
  inverse : ∃ G, s.Light G ∧ Ev i, ∀ j, Function.LeftInverse (G i j) (F i j)

/-- Forward estimates at a time. -/
structure Controlled (F : s.Paths) (t : RepresentativeSequence ℝ) : Prop where
  joint (j : s.Keys) (x : RepresentativeSequence R3) :
    JGood s.l.H (fun i => (F i (j i)).disp) (fun i => (t i, x i))
  light : s.Light (fun i j => F i j (t i))

/-- Motion estimates at a time. -/
structure TameAt (F : s.Paths) (t : RepresentativeSequence ℝ) : Prop where
  fwd : s.Controlled F t
  bwd : s.Controlled (fun i j => (F i j).symm) t

def Tame (F : s.Paths) : Prop :=
  ∀ t, s.TameAt F t

/-- Joint and spatial together on one side (forward or backward). -/
def FineSide (i : ℕ) (F : Motion) (t : ℝ) (x : R3) (c : ℕ) : Prop :=
  JB (s.l.H i ^ c) F.disp (t, x) ∧
  JB (s.l.mass i x ^ c) (fun y => F t y - y) x

/-- Internal version of motion estimates. -/
structure Fine (i : ℕ) (c : ℕ) (F : Motion) : Prop where
  fwd (t x) : s.FineSide i F t x c
  bwd (t x) : s.FineSide i F.symm t x c

/-- The wave train requirement includes affine dependence on data.
`b` is an overall cost. -/
structure Scored (i : ℕ) (b : ℝ) (F : s.J i → Motion)
    (w : s.J i → ℝ → VF) : Prop where
  score (j) : IsScore (F j) envelope (s.support i) (s.allowed i) b (b / s.l.prec i) (w j)
  lip {n j a d} : s.near i n j a d → ∑ k, a k = 0 → ∀ t x,
    ‖∑ k, a k • w (j k) t x‖ ≤ b * d

/-- Exposure goal for a performance at each time. Includes a credit parameter
which must be a bounded natural number; this will allow paying for a bounded
number of nested conjugations. -/
abbrev Aim := ∀ i, s.J i → ℝ → VF → ℕ → Prop

/-- A successful performance. Intermediate maps must obey the exposure
constraint `A`. The motion `F` sends `u` to `v`, exposure measured in `F`
itself (not composed with `u`). -/
structure Performance (i : ℕ) (c : ℕ) (u v : s.J i → VF) (A : s.J i → ℝ → VF → ℕ → Prop)
    (F : s.J i → Motion) : Prop where
  move (j) : (F j).IsMove
  support (j) : (F j).SupportedIn (s.support i)
  fine (j) : s.Fine i c (F j)
  scored : ∃ w, s.Scored i (s.l.H i ^ c) F w
  endpoint (j x) : F j 1 (u j x) = v j x
  exposure (j t) : t ∈ Icc (0 : ℝ) 1 → ∃ n ≤ c, A j t (F j t) n

def Plays (u v : s.Fields) (A : s.Aim) : Prop :=
  ∃ c, Ev i, ∃ F, s.Performance i c (u i) (v i) (A i) F

/-- Ability to play the endpoint subject to the aim. -/
abbrev Play (v : s.Fields) (A : s.Aim) :=
  s.Plays (fun _ _ => id) v A

/-- Target segment of an autonomous field. -/
structure Segment (v : s.Fields) (a : RepresentativeSequence ℝ) (F : s.Paths) : Prop where
  duration : Cheap s.l.N a
  init : Ev i, ∀ j, F i j 0 = id
  velocity : Ev i, ∀ j t, (F i j).velocity t = a i • v i j
  support : Ev i, ∀ j, (F i j).SupportedIn (s.support i)
  tame : ∀ (t : RepresentativeSequence ℝ), (Ev i, t i ∈ Icc (0 : ℝ) 1) → s.TameAt F t

structure Tolerance (δ : RepresentativeSequence ℝ) : Prop where
  pos : Ev i, 0 < δ i
  cheap : Cheap s.l.H (fun i => (δ i)⁻¹)

/-- Map `g` stays close enough to `f` up to excursions. -/
def Shadows (i : ℕ) (δ : ℝ) (g f : VF) (c : ℕ) : Prop :=
  ∃ k : ℝ, |k| ≤ c * s.l.K i ^ 8 ∧
    ∀ x, ∃ y, dist y (f x) ≤ δ ∧ s.rel i k y (g x)

def tracks (F : s.Paths) (δ : RepresentativeSequence ℝ) : s.Aim :=
  fun i j _ g c => ∃ τ ∈ Icc (0 : ℝ) 1, s.Shadows i (δ i) g (F i j τ) c

/-- Reachability: play any segment (of affordable times, well controlled)
exactly, staying close to it up to excursions. -/
structure Reach (v : s.Fields) : Prop extends s.Solid v where
  play {a F δ} : s.Segment v a F → s.Tolerance δ →
    s.Play (fun i j => F i j 1) (s.tracks F δ)

/-- The final (time-dependent) target movement for synthesis. -/
structure Target (F : s.Paths) : Prop where
  init : Ev i, ∀ j, F i j 0 = id
  base (t : RepresentativeSequence ℝ) : s.BaseMap (fun i j => F i j (t i))
  jet (j : s.Keys) (t : RepresentativeSequence ℝ) (x : RepresentativeSequence R3) :
    JGood (s.l.weight x) (fun i => Function.uncurry (F i (j i)).velocity)
      (fun i => (t i, x i))
  reach (t : RepresentativeSequence ℝ) : s.Reach (fun i j => (F i j).velocity (t i))

/-- Synchronous shadowing. -/
def sync (F : s.Paths) (δ : RepresentativeSequence ℝ) : s.Aim :=
  fun i j t g c => s.Shadows i (δ i) g (F i j t) c

end

section

/-! ## Estimates for motions and their compositions -/

variable {s : Scene}

section Maps

variable {F G : s.Fields}

theorem Light.disp (h : s.Light F) (j : s.Keys) (x : RepresentativeSequence R3) :
    JGood (s.l.weight x) (fun i y => F i (j i) y - y) x := h j x

theorem Light.reg (h : s.Light F) (j : s.Keys) (x : RepresentativeSequence R3) :
    JReg (s.l.weight x) (fun i => F i (j i)) x :=
  (h.disp j x).reg_of_sub JReg.id

theorem Light.weight (h : s.Light F) (j : s.Keys) (x : RepresentativeSequence R3) :
    Cheap (s.l.weight x) (s.l.weight (fun i => F i (j i) (x i))) :=
  s.l.weight_trans (h.disp j x).val

theorem Light.congr (h : s.Light F) (e : Ev i, ∀ j x, G i j x = F i j x) :
    s.Light G := by
  intro j x
  apply (h.disp j x).congr
  internal i
  intro y
  simp only [e]

theorem Light.trans (hf : s.Light F) (hg : s.Light G) :
    s.Light (fun i j x => G i j (F i j x)) := by
  intro j x
  have h := (hg.disp j _).weaken (hf.weight j x)
  apply ((h.comp_reg (hf.reg j x)).add (hf.disp j x)).congr
  exact holds_of_all fun _ _ => (sub_add_sub_cancel ..).symm

theorem Light.id : s.Light (fun _ _ x => x) := by
  intro j x
  simp only [sub_self]
  exact JGood.zero

namespace BaseMap

theorem congr (h : s.BaseMap F) (e : Ev i, ∀ j x, G i j x = F i j x) :
    s.BaseMap G where
  light := h.light.congr e
  inverse := by
    obtain ⟨g, hg, h₁⟩ := h.inverse
    refine ⟨g, hg, ?_⟩
    internal i
    intro j x
    rw [e]
    exact h₁ j x

theorem trans (hf : s.BaseMap F) (hg : s.BaseMap G) :
    s.BaseMap (fun i j x => G i j (F i j x)) where
  light := hf.light.trans hg.light
  inverse := by
    obtain ⟨_, hf', e⟩ := hf.inverse
    obtain ⟨_, hg', d⟩ := hg.inverse
    refine ⟨_, hg'.trans hf', ?_⟩
    internal i
    intro j x
    dsimp only
    rw [d j _, e j _]

theorem id : s.BaseMap (fun _ _ x => x) :=
  ⟨.id, _, .id, holds_of_all fun _ _ _ => rfl⟩

end BaseMap
end Maps

variable {F G : s.Paths} {t : RepresentativeSequence ℝ}

namespace Controlled

theorem reg (h : s.Controlled F t) (j : s.Keys) (x : RepresentativeSequence R3) :
    JReg s.l.H (fun i (p : ℝ × R3) => F i (j i) p.1 p.2) (fun i => (t i, x i)) :=
  (h.joint j x).reg_of_sub JReg.id.snd

theorem trans (hf : s.Controlled F t) (hg : s.Controlled G t) :
    s.Controlled (fun i j => (F i j).trans (G i j)) t where
  light := hf.light.trans hg.light
  joint j x := by
    have hf' := JReg.id.fst.prodMk (hf.reg j x)
    apply (((hg.joint j _).comp_reg hf').add (hf.joint j x)).congr
    internal i
    intro p
    exact (sub_add_sub_cancel ..).symm

theorem reparam {k : RepresentativeSequence (ℝ → ℝ)} (h : s.Controlled F (fun i => k i (t i)))
    (hk : JReg s.l.H k t) (hk' : ∀ i, ContDiff ℝ ∞ (k i)) :
    s.Controlled (fun i j => (F i j).reparam (k i) (hk' i)) t where
  light := h.light
  joint j x :=
    let hi := JReg.id (x := fun i => (t i, x i)) (P := s.l.H)
    (h.joint j x).comp_reg ((hi.fst.post hk).prodMk hi.snd)

theorem agrees (h : s.Controlled F t)
    (e : Ev i, ∀ j, (G i j).AgreesAt (F i j) (t i)) :
    s.Controlled G t where
  light := by
    apply h.light.congr
    internal i
    intro j x
    obtain ⟨_, ht, _, he⟩ := e j
    exact congrFun (he _ ht) x
  joint j x := by
    obtain ⟨c, hc⟩ := h.joint j x
    refine ⟨c, ?_⟩
    internal i
    exact fun k => (e (j i)).jetNorm (hc k)

theorem of_stationary {f : s.Fields} (hf : s.Light f)
    (e : Ev i, ∀ j t x, F i j t x = f i j x) :
    s.Controlled F t where
  light := hf.congr (e.mono fun _ hi j => hi j _)
  joint j x := by
    have h := (hf.disp j x).weaken s.l.weight_H
    have hi := JReg.id (x := fun i => (t i, x i)) (P := s.l.H)
    apply (h.comp_reg hi.snd).congr
    internal i
    intro p
    rw [Motion.disp, e]

end Controlled

namespace TameAt

theorem trans (hf : s.TameAt F t) (hg : s.TameAt G t) :
    s.TameAt (fun i j => (F i j).trans (G i j)) t :=
  ⟨hf.fwd.trans hg.fwd, hg.bwd.trans hf.bwd⟩

theorem symm (h : s.TameAt F t) :
    s.TameAt (fun i j => (F i j).symm) t :=
  ⟨h.bwd, h.fwd⟩

theorem base (h : s.TameAt F t) :
    s.BaseMap (fun i j => F i j (t i)) :=
  ⟨h.fwd.light, _, h.bwd.light, holds_of_all fun _ _ _ => Motion.symm_apply_apply ..⟩

theorem reparam {k : RepresentativeSequence (ℝ → ℝ)} (h : s.TameAt F (fun i => k i (t i)))
    (hk : JReg s.l.H k t) (hk' : ∀ i, ContDiff ℝ ∞ (k i)) :
    s.TameAt (fun i j => (F i j).reparam (k i) (hk' i)) t :=
  ⟨h.fwd.reparam hk hk', h.bwd.reparam hk hk'⟩

theorem agrees (h : s.TameAt F t)
    (e : Ev i, ∀ j, (G i j).AgreesAt (F i j) (t i)) :
    s.TameAt G t :=
  ⟨h.fwd.agrees e, h.bwd.agrees (e.mono fun _ hi j => (hi j).invert)⟩

end TameAt

theorem Tame.of_stationary {f : s.Fields} (hf : s.BaseMap f)
    (e : Ev i, ∀ j t x, F i j t x = f i j x) :
    s.Tame F := by
  intro t
  refine ⟨.of_stationary hf.light e, ?_⟩
  obtain ⟨g, hg, eq⟩ := hf.inverse
  apply Controlled.of_stationary hg
  internal i
  intro j t x
  obtain ⟨y, rfl⟩ := ((F i j).bijective t).2 x
  rw [Motion.symm_apply_apply, e, eq j _]

theorem Fine.bound {i c f} (h : s.Fine i c f) : f.Bound (s.l.H i ^ c) := by
  refine ⟨one_le_pow₀ (s.l.H.one i), fun k p => ?_, fun k p => ?_⟩
  · rw [one_div]
    exact (h.fwd p.1 p.2).1 k
  · rw [one_div]
    exact (h.bwd p.1 p.2).1 k

theorem FineSide.mono {i f t x a b} (h : s.FineSide i f t x a) (hab : a ≤ b) :
    s.FineSide i f t x b :=
  ⟨h.1.mono_pow (s.l.H.one i) hab, h.2.mono_pow (s.l.mass_one i x) hab⟩

theorem Fine.mono {i a b f} (h : s.Fine i a f) (hab : a ≤ b) : s.Fine i b f :=
  ⟨fun t x => (h.fwd t x).mono hab, fun t x => (h.bwd t x).mono hab⟩

theorem Tame.of_fine {c : ℕ} (h : Ev i, ∀ j, s.Fine i c (F i j)) : s.Tame F := by
  intro t
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro j x <;> refine ⟨c, h.mono fun i hi => ?_⟩
  · exact ((hi (j i)).fwd (t i) (x i)).1
  · exact ((hi (j i)).fwd (t i) (x i)).2
  · exact ((hi (j i)).bwd (t i) (x i)).1
  · exact ((hi (j i)).bwd (t i) (x i)).2

private theorem uniform_control (h : ∀ t, s.Controlled F t) :
    ∃ c, Ev i, ∀ u : s.J i × ℝ × R3, s.FineSide i (F i u.1) u.2.1 u.2.2 c := by
  refine uniform_exists _ (fun _ _ _ _ e g => FineSide.mono g e) ?_
  intro u
  have g := h (fun i => (u i).2.1)
  exact (g.joint (fun i => (u i).1) (fun i => (u i).2.2)).pair (g.light _ _)

theorem Tame.fine (h : s.Tame F) :
    ∃ c, Ev i, ∀ j, s.Fine i c (F i j) := by
  obtain ⟨a, ha⟩ := uniform_control fun t => (h t).fwd
  obtain ⟨b, hb⟩ := uniform_control fun t => (h t).bwd
  refine ⟨max a b, ?_⟩
  internal i
  exact fun j => ⟨fun t x => (ha (j, t, x)).mono (le_max_left ..),
    fun t x => (hb (j, t, x)).mono (le_max_right ..)⟩

end

section

/-! ## Concatenating performances -/

variable {s : Scene}

theorem Scored.mono {i : ℕ} {b d : ℝ} {F w} (h : s.Scored i b F w)
    (hb : 0 < b) (hbd : b ≤ d) : s.Scored i d F w where
  score j := (h.score j).mono hb hbd
    (div_le_div_of_nonneg_right hbd (s.l.prec_pos i).le)
  lip he ha t x := (h.lip he ha t x).trans (mul_le_mul_of_nonneg_right hbd (s.nonneg he))

theorem Performance.mono {i c d : ℕ} {u v A F} (h : s.Performance i c u v A F)
    (hcd : c ≤ d) : s.Performance i d u v A F where
  move := h.move
  support := h.support
  fine j := (h.fine j).mono hcd
  scored := h.scored.imp fun _ hw =>
    hw.mono (pow_pos (s.l.H.pos i) _) (pow_le_pow_right₀ (s.l.H.one i) hcd)
  endpoint := h.endpoint
  exposure j t ht :=
    let ⟨n, hn, ha⟩ := h.exposure j t ht
    ⟨n, hn.trans hcd, ha⟩

theorem Play.of {v A} {F : s.Paths} {b : RepresentativeSequence ℝ}
    (hf : s.Tame F) (hb : Cheap s.l.H b)
    (c : ℕ)
    (h : Ev i,
      0 < b i ∧ (∃ w, s.Scored i (b i) (F i) w) ∧
      ∀ j, (F i j).IsMove ∧ (F i j).SupportedIn (s.support i) ∧ F i j 1 = v i j ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∃ n ≤ c, A i j t (F i j t) n) :
    s.Play v A := by
  obtain ⟨d, hd⟩ := hf.fine
  obtain ⟨e, he⟩ := hb.bound
  refine ⟨max c (max d e), ?_⟩
  internal i
  obtain ⟨hp, ⟨w, hw⟩, h⟩ := h
  refine ⟨F i, fun j => (h j).1, fun j => (h j).2.1,
    fun j => (hd j).mono (le_max_of_le_right (le_max_left ..)), ⟨w, ?_⟩,
    fun j => congrFun (h j).2.2.1, fun j t ht => ?_⟩
  · exact hw.mono hp (he.trans (pow_le_pow_right₀ (s.l.H.one i)
      (le_max_of_le_right (le_max_right ..))))
  · obtain ⟨n, hn, ha⟩ := (h j).2.2.2 t ht
    exact ⟨n, le_max_of_le_left hn, ha⟩

/-- Rebase a performance and change its goal (can pay an extra credit). -/
theorem Play.use {w : s.Fields} {A : s.Aim} (h : s.Play w A) {u v : s.Fields}
    {B : s.Aim} (he : Ev i, ∀ j x, w i j (u i j x) = v i j x)
    (hg : Ev i, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ f n, A i j t f n → ∃ m ≤ n + 1, B i j t f m) :
    s.Plays u v B := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + 1, ?_⟩
  internal i
  obtain ⟨F, hf⟩ := hc
  have hf' := hf.mono (Nat.le_succ _)
  refine ⟨F, hf.move, hf.support, hf'.fine, hf'.scored,
    fun j x => (hf.endpoint j _).trans (he j x), fun j t ht => ?_⟩
  obtain ⟨n, hn, ha⟩ := hf.exposure j t ht
  obtain ⟨m, hm, hb⟩ := hg j t ht _ _ ha
  exact ⟨m, hm.trans (Nat.succ_le_succ hn), hb⟩

/-- Replace a global aim by the stronger goal for slot m: after the endpoint
already attained, whatever the global time between nodes m and m+1. -/
def slot {J : Type} (A : J → ℝ → VF → ℕ → Prop) (n m : ℕ) (u : J → VF) :
    J → ℝ → VF → ℕ → Prop :=
  fun j _ f c => ∀ t ∈ Icc (node n m) (node n (m + 1)), A j t (f ∘ u j) c

open Motion

private def assemble {J : Type} (f : ℕ → J → Motion) (n : ℕ) (j : J) : Motion :=
  Motion.chain (node n) (fun m => f m j) n

/-- The slot performances required to assemble one long performance. -/
structure Links (s : Scene) (i n c : ℕ) (A : s.J i → ℝ → VF → ℕ → Prop)
    (u : ℕ → s.J i → VF) (f : ℕ → s.J i → Motion) : Prop where
  pos : 0 < n
  init : ∀ j, u 0 j = id
  perf (m) : m < n → s.Performance i c (u m) (u (m + 1)) (slot A n m (u m)) (f m)

namespace Links

variable {i n c : ℕ} {A : s.J i → ℝ → VF → ℕ → Prop}
variable {u : ℕ → s.J i → VF} {f : ℕ → s.J i → Motion}
variable (h : Links s i n c A u f)
include h

private theorem valid (j : s.J i) : Motion.IsChain (node n) (fun m => f m j) n :=
  ⟨fun m _ => node_lt h.pos m, fun m hm => (h.perf m hm).move j⟩

private theorem prefix_eq (j : s.J i) {m : ℕ} (hm : m ≤ n) (t : ℝ) (x : R3) :
    Motion.endpoints (fun k => f k j) m t x = u m j x := by
  induction m with
  | zero => rw [h.init]; rfl
  | succ m ih =>
    rw [Motion.endpoints, Motion.trans_apply, ih (Nat.le_of_succ_le hm), Motion.freeze_apply]
    exact (h.perf m hm).endpoint j x

private theorem result (j : s.J i) :
    (assemble f n j).IsMove ∧ (assemble f n j).SupportedIn (s.support i) ∧
    assemble f n j 1 = u n j ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∃ k ≤ c, A j t (assemble f n j t) k := by
  have g := h.valid j
  have hn := node_last h.pos
  unfold assemble
  refine ⟨g.isMove node_zero.ge hn.le,
    Motion.supportedIn_chain (fun m hm => (h.perf m hm).support j), ?_, ?_⟩
  · rw [g.after hn.le]
    exact funext (h.prefix_eq j le_rfl 1)
  intro t ht
  obtain ⟨m, hm, ht'⟩ := node_cases h.pos ht
  rw [g.on hm ht']
  let τ := (t - node n m) / (node n (m + 1) - node n m)
  have hp := sub_pos.mpr (node_lt h.pos m)
  have hτ : τ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht'.1) hp.le,
      (div_le_one hp).mpr (sub_le_sub ht'.2 le_rfl)⟩
  obtain ⟨k, hk, ha⟩ := (h.perf m hm).exposure j τ hτ
  refine ⟨k, hk, ?_⟩
  convert ha t ht' using 1
  funext x
  rw [Motion.trans_apply, h.prefix_eq j hm.le]
  rfl

private theorem scored :
    ∃ w, s.Scored i (s.l.H i ^ c * n) (assemble f n) w := by
  have hb := pow_pos (s.l.H.pos i) c
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast h.pos
  have hp : (0 : ℝ) < n := zero_lt_one.trans_le h₁
  choose! w hw using fun m hm => (h.perf m hm).scored
  have sc j := ScoreOn.chain (h.valid j) (fun m hm => (hw m hm).score j)
    hb (div_nonneg hb.le (s.l.prec_pos i).le) h₁ (fun m _ => by rw [node_sub, inv_inv])
    (s.zero i) (fun r _ hv => s.smul i r _ hv)
  refine ⟨fun j => chainField (node n) (fun m => w m j) n, ?_, ?_⟩
  · intro j
    unfold assemble
    rw [mul_div_right_comm]
    simpa only [node_zero, node_last h.pos] using (sc j).1
  intro _ j a d he ha t x
  by_cases ht : t ≤ node n 0 ∨ node n n ≤ t
  · have eq j := (sc j).1.pulsed.rest t
      (fun h' => ht.elim h'.1.not_ge h'.2.not_ge)
    simp only [eq, Pi.zero_apply, smul_zero, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg (mul_nonneg hb.le hp.le) (s.nonneg he)
  obtain ⟨m, hm, ht'⟩ :=
    (Motion.chain_cases (node n) n t).resolve_left (fun h => ht (.inl h))
      |>.resolve_left (fun h => ht (.inr h))
  have eq j := (sc j).2 m hm t ht'
  simp only [eq, slotField, node_sub, one_div, inv_inv, Pi.smul_apply]
  simp_rw [smul_comm _ (n : ℝ)]
  rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg hp.le,
    mul_comm (s.l.H i ^ c), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hw m hm).lip he ha _ _) hp.le

end Links

variable {u : ∀ i, ℕ → s.J i → VF} {A : s.Aim} {n : RepresentativeSequence ℕ}

private theorem tameSlot {F : s.Paths} (hf : s.Tame F) (m : RepresentativeSequence ℕ)
    (hn : Cheap s.l.H (fun i => (n i : ℝ))) :
    s.Tame (fun i j => (F i j).slot (node (n i) (m i)) (node (n i) (m i + 1))) := by
  intro t
  let a i := node (n i) (m i)
  let b i := node (n i) (m i + 1)
  let k i (x : ℝ) := (x - a i) / (b i - a i)
  have hk : JReg s.l.H k t := by
    apply ((JReg.id (x := t)).center.mul (JGood.const hn)).congr
    internal i
    intro y
    simp only [k, a, b, node_sub, div_eq_mul_inv, inv_inv]
    ring
  exact TameAt.reparam (hf _) hk (fun _ => (contDiff_id.sub contDiff_const).div_const _)

private theorem tameAssemble {f : ∀ i, ℕ → s.J i → Motion} {c : ℕ}
    (h : Ev i, Links s i (n i) c (A i) (u i) (f i))
    (hu : ∀ m : RepresentativeSequence ℕ, (Ev i, m i < n i) → s.BaseMap (fun i => u i (m i)))
    (hn : Cheap s.l.H (fun i => (n i : ℝ))) :
    s.Tame (fun i => assemble (f i) (n i)) := by
  intro t
  obtain ⟨m, hm⟩ := holds_exists.mp (h.mono fun i hi => chain_slot (node (n i)) hi.pos (t i))
  obtain ⟨hm, ha⟩ := holds_and.mp hm
  have hp : s.Tame (fun i j => Motion.endpoints (fun k => f i k j) (m i)) := by
    apply Tame.of_stationary (hu m hm)
    internal i
    intro j t x
    exact h.prefix_eq j hm.le t x
  have hf : s.Tame (fun i => f i (m i)) := by
    apply Tame.of_fine (c := c)
    internal i
    exact (h.perf _ hm).fine
  apply ((hp t).trans (tameSlot hf m hn t)).agrees
  exact (h.and ha).mono fun _ hi j => hi.2 _ (hi.1.valid j)

/-- To assemble a chain it suffices to prove each slot can individually be
performed from one prescribed node map to the next, as long as the node
maps have good spatial estimates. The number of slots must have cheap
overall cost but need not be cheap for the spatial budgets.

Both the performance hypothesis and the estimates on the node maps can be
proved one (sequence of) indices at a time. Uniformity and assembly are
automatic. -/
theorem play_chain (u : ∀ i, ℕ → s.J i → VF)
    (hn : Cheap s.l.H (fun i => (n i : ℝ))) (hp : Ev i, 0 < n i)
    {v : s.Fields}
    (h₀ : Ev i, ∀ j, u i 0 j = id)
    (h₁ : Ev i, ∀ j, u i (n i) j = v i j)
    (hs : ∀ m : RepresentativeSequence ℕ, (Ev i, m i < n i) →
      s.BaseMap (fun i => u i (m i)) ∧
      s.Plays (fun i => u i (m i)) (fun i => u i (m i + 1))
        (fun i => slot (A i) (n i) (m i) (u i (m i)))) :
    s.Play v A := by
  let feasible i m c :=
    m < n i → ∃ F, s.Performance i c (u i m) (u i (m + 1)) (slot (A i) (n i) m (u i m)) F
  have mono : ∀ i m, Monotone (feasible i m) :=
    fun _ _ _ _ e f hm => (f hm).imp fun _ hz => hz.mono e
  have each (m : RepresentativeSequence ℕ) : ∃ c, Ev i, feasible i (m i) c := by
    rcases holds_em (fun i => m i < n i) with h | h
    · obtain ⟨c, hc⟩ := (hs m h).2
      exact ⟨c, hc.mono fun _ hi _ => hi⟩
    · exact ⟨0, h.mono fun _ hi hm => (hi hm).elim⟩
  obtain ⟨c, hc⟩ := uniform_exists feasible mono each
  have hex : Ev i, ∃ f, Links s i (n i) c (A i) (u i) f := by
    internal i
    choose! f hf using fun m hm => hc m hm
    exact ⟨f, hp, h₀, hf⟩
  obtain ⟨f, hf⟩ := holds_exists_dep.mp hex
  apply Play.of (tameAssemble hf (fun m hm => (hs m hm).1) hn) ((s.l.H.cheap_pow c).mul hn) c
  internal i [hf, h₁]
  refine ⟨mul_pos (pow_pos (s.l.H.pos i) _) (Nat.cast_pos.mpr hf.pos),
    hf.scored, fun j => ?_⟩
  rw [← h₁]
  exact hf.result j

end

end VorticityPreparation.PotentialSynthesis.Scene

end

end OAI.MathematicalPhysics.NavierStokes
