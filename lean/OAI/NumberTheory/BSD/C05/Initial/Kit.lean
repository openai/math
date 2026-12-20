module

public import OAI.NumberTheory.BSD.C05.Initial.Tether
public import OAI.NumberTheory.BSD.C05.Initial.Replica
public import OAI.NumberTheory.BSD.C05.Var.Border.Theory
import OAI.NumberTheory.BSD.C05.Env.Instances

/-!
# Extracting the frame inputs

Start from a kit: a local two-pair reel at each width z > 2,
and a way of mounting large banks of repeated pairs on geometric
stencils with suitable border data.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Stage Stage.Obj
open Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.C05.Initial

open MRP Term Paints Variation

variable {P S : Type} [Fintype P]
variable {s : Scope} {π : S → Equiv.Perm P}

abbrev Wide := {z : ℝ // 2 < z}
def four : Wide := ⟨4, by norm_num⟩

def backdrop (ι : Bool → Type) (z : ℝ) : DWidth ι := z • 1

structure Shading (p : Patch (idx s) (Reel.CompatWith π)) (t : Rec P) where
  B : Border (idx s) (probe P)
  center : B.A = backdrop _ 4
  ray : B.C.push (1 : (tone P).Swatch) = backdrop _ (tintSq P)
  tr : (1 : (tone P).Swatch) ⬝ₘ B.D = diagonal t
  slope (i : {a // Reel.CompatWith π t a}) :
    let x := (p.shard t i).leaf
    x.face.val.PD (B.A + x.width) → ∀ b, B.slope x b = Sep.permForm (π i.val)

structure Screen (π : S → Equiv.Perm P) where
  s : Scope
  p : Patch (idx s) (Reel.CompatWith π)
  shade (t : Rec P) : Nonempty {a // Reel.CompatWith π t a} → Nonempty (Shading p t)

variable {M : MarkAlg} {C : Stage} [C.Tensor] [C.Full] {W : Ground M C}

/-- Local reels at all widths. -/
structure ReelSet (C : Stage) [C.Tensor] [C.Full] where
  I : Type
  r : Wide → Reel C I
  valid (z) : (r z).Valid
  clear : (r four).Clear
  pair_vol (z b) : ((r z).slot b).Y.vol = z.val ^ 2
  layer_vol (b i) : (((r four).slot b).pair.layer i).vol = 8

/-- Ability to mount the reels. -/
def ReelSet.Products (R : ReelSet C) (W : Ground M C) : Prop :=
  ∀ (P S : Type) [Fintype P] [Nonempty P] (π : S → Equiv.Perm P),
  ∃ d : Screen π, ∀ z : Wide, Nonempty ((R.r z).Mount π
    ((d.p.pattern (backdrop _ z.val)).stencil W))

def Kit (W : Ground M C) : Prop := ∃ R : ReelSet C, R.Products W

/-! ## Quantitative extraction -/

structure StudioData (W : Ground M C) : Prop where
  vol {ι : Bool → Type} [∀ b, Finite (ι b)] (x : Vtx ι) :
    ((W ι).obj x).vol = x.face.val.cap x.width
  art {P : Type} [Fintype P] (S : Setting W (probe P)) :
    Nonempty S.Art

namespace Screen

variable (d : Screen π)

def world (z : ℝ) : World := groundWorld (backdrop (idx d.s) z)

@[implicit_reducible]
def ambient (W : Ground M C) (z : ℝ) :=
  (W (d.world z).site.ax).obj (d.p.printAt (d.world z)).root

@[implicit_reducible]
def project (W : Ground M C) (z : ℝ) : Stencil (d.ambient W z) (Reel.CompatWith π) :=
  d.p.stencil W (d.world z)

end Screen

variable {n : ℕ} {K σ ε : ℝ}

structure Cue (W : Ground M C) (r : Sep.Record C K n) (d : Screen r.π) (σ : ℝ) : Prop where
  vol (z : ℝ) (h : 2 < z) : (d.ambient W z).vol = z ^ axesCount r.P
  laws (z : ℝ) (h : 2 < z) : (d.project W z).Laws r.X
  flat : ∃ m > 0, ∀ t i, ((d.project W 4).lanes r.X t i).vol = m
  out : (d.project W 4).RichOut r σ

namespace Cue

variable (W) (r : Sep.Record C K n) (d : Screen r.π)

def sample (i : Rec r.P) (t s : ℝ) :=
  len ((d.project W (4 - t * tintSq r.P)).gradeCut (cut r.flag s) i)


variable {W r d} (h : Cue W r d σ)
include h

theorem shortcut (s : ℝ) :
    ∃ u, ∀ᶠ t in 𝓝[≥] 0,
      ∑ i, sample W r d i t s = u * (4 - t * tintSq r.P) ^ axesCount r.P := by
  have g : Continuous (fun t => 4 - t * tintSq r.P) := by fun_prop
  refine ⟨len (cut r.flag s), ?_⟩
  filter_upwards [g.continuousWithinAt.eventually (lt_mem_nhds (a := 2) (by norm_num))]
    with t ht
  unfold sample
  rw [(h.laws _ ht).sum_len_gradeCut, h.vol _ ht, mul_comm]

theorem zero (i s) :
    sample W r d i 0 s = len (cut ((d.project W 4).grade r.flag i) s) := by
  rw [sample, zero_mul, sub_zero, h.out.laws.cut_grade]

theorem flatLaw : FlatLaw (ρ := r.liftPerm Bool) (d.project W 4) r.X := by
  obtain ⟨m,_,hm⟩ := h.flat
  exact ⟨fun _ => m, hm⟩

variable (t : Rec r.P)

local notation "J" => {i // Reel.CompatWith r.π t i}
local notation "D" => d.project W 4
local notation "tracks" => Stencil.lanes D r.X t
local notation "mass" => Obj.vol (C.pi tracks)

theorem lane_pos (i) : 0 < (tracks i).vol := by
  obtain ⟨_,hm,he⟩ := h.flat
  rwa [he]

theorem mass_pos [Nonempty J] : 0 < mass := by
  rw [vol_pi]
  exact Finset.sum_pos (fun i _ => h.lane_pos t i) Finset.univ_nonempty

omit h in
theorem empty [IsEmpty J] (z : ℝ) :
    (C.pi ((d.project W z).lanes r.X t)).vol = 0 := by
  rw [vol_pi, Finset.univ_eq_empty, Finset.sum_empty]

omit h in
theorem empty_sample [IsEmpty J] (a s) : sample W r d t a s = 0 := by
  refine le_antisymm ((len_mono le_top).trans_eq ?_) (len_nonneg _)
  exact empty ..

section

variable [C.TensorVol] (v : StudioData W) (b : Shading d.p t)

omit h in
include v in
theorem capacity (i) :
    let u := d.p.lane r.X t i
    (tracks i).vol = u.coeff.vol * u.offset.face.val.cap (b.B.A + u.offset.width) := by
  intro u
  change (u.coeff ⊗ₒ (W (idx d.s)).obj
    (Term.shift u.offset (d.world 4).site (d.world 4).v)).vol = _
  rw [TensorVol.vol_tens]
  unfold Screen.world
  have e : u.offset = vx u.offset.face.val u.offset.width := rfl
  rw [v.vol, e, groundWorld_shift, b.center]
  rfl

include v b in
private theorem invoice_real [Nonempty J] [CanvasTheory] :
    ∃ y : Bill (diagonal t) (sample W r d t), ∀ n δ C' ε, 0 < n → 0 ≤ C' →
      Live n δ C' ε (sectors tracks) (r.π ∘ Subtype.val)
        ((D).grade r.flag t) y.loss → Flash W δ C' ε := by
  have hm := h.mass_pos t
  let S : Setting W (probe r.P) := {
    base := d.s
    B₀ := b.B
    μ₀ := mass⁻¹
    μ₀_pos := inv_pos.mpr (hm)
    Lane := J
    lane := d.p.lane r.X t
    w i := mass⁻¹ * (tracks i).vol
    w_pos i := mul_pos (inv_pos.mpr (hm)) (h.lane_pos t i)
    w_eq i := congrArg (_ * ·) (capacity t v b i)
    g i _ := Sep.permForm (r.π i.val)
    g_eq i hp := (funext (b.slope i hp)).symm
  }
  have swept (a : ℝ) : groundWorld (sweep S a) = d.world (4 - a * tintSq r.P) := by
    change groundWorld (b.B.A - a • b.B.C.push (1 : (tone r.P).Swatch)) =
      groundWorld (backdrop _ _)
    rw [b.center, b.ray, backdrop, backdrop, backdrop, smul_smul, sub_smul]
  obtain ⟨p⟩ := v.art S
  have hw : d.world 4 = groundWorld S.B₀.A := congrArg groundWorld b.center.symm
  refine invoice p hw (inv_mul_cancel₀ hm.ne') (fun _ _ => rfl) b.tr
    (h.out.simple t) _ (fun s => ?_)
  refine ⟨_, d.p.pp W r.X t (cut r.flag s), h.out.laws.cut_grade r.flag t s, fun a => ?_⟩
  rw [swept]
  rfl

include v in
theorem bills [CanvasTheory] :
    ∃ y : Bill (diagonal t) (sample W r d t), 0 < mass → ∀ n δ C' ε, 0 < n → 0 ≤ C' →
      Live n δ C' ε (sectors tracks) (r.π ∘ Subtype.val)
        ((D).grade r.flag t) y.loss → Flash W δ C' ε := by
  rcases isEmpty_or_nonempty J with hj|hj
  · exact ⟨Bill.empty (fun _ => .of_forall fun _ => empty_sample ..),
      fun hm => (hm.ne' (empty ..)).elim⟩
  · obtain ⟨b⟩ := d.shade _ hj
    exact (h.invoice_real t v b).imp fun _ k _ => k

end

end Cue

theorem Cue.flash [CanvasTheory] [C.Rational] [C.TensorVol]
    {r : Sep.Record C K n} {d : Screen r.π}
    (h : Cue W r d (budget K ε)) (v : StudioData W) (hn : 0 < n)
    (hK : 0 < K) (he : 0 < ε) :
    Flash W (liveδ K) (liveC K) ε := by
  choose b hb using fun t => h.bills t v
  obtain ⟨t,pos,live⟩ := pick r (d.project W 4) hn hK he
    (by rw [h.vol _ (by norm_num)]; positivity)
    h.flatLaw h.out _ b h.shortcut h.zero
  exact hb t pos _ _ _ _ hn (liveC_pos hK).le live

/-! ## Applying recording -/

variable [C.TensorVol] [C.TensorFlat]

namespace ReelSet.Products

theorem cue [Recording] [Stencil.Grading] {R : ReelSet C}
    (h : R.Products W)
    (r : Sep.Record C K n)
    (out : ((R.r four).stencil r.π).RichOut r σ) :
    ∃ d, Cue W r d σ := by
  obtain ⟨d, hd⟩ := h _ _ r.π
  have mount (z : Wide) : Nonempty ((R.r z).Mount r.π (d.project W z.val)) := by
    unfold Screen.project Screen.ambient Patch.stencil Screen.world
    rw [d.p.print_ground]
    exact hd z
  let m z := (mount z).some
  have l (z : Wide) : (d.project W z.val).Laws r.X :=
    Stencil.Grading.laws
      ((m z).valid (Recording.valid ((R.valid z).spans r.P) (r.liftPerm Bool))) r.X
  refine ⟨d, ?_, fun z hz => l ⟨z,hz⟩, ?_, ?_⟩
  · intro z hz
    refine ((m ⟨z,hz⟩).ambientVol).trans ?_
    simp only [R.pair_vol, Finset.prod_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, ← pow_mul, ← mul_assoc, axesCount]
    rfl
  · refine ⟨(8 : ℝ) ^ Fintype.card (Bool × r.P), by positivity, fun t i => ?_⟩
    change (r.X i.val ⊗ₒ (d.project W four.val).target t i).vol = _
    rw [TensorVol.vol_tens, r.vol_one, one_mul, (m four).targetVol]
    simp [R.layer_vol]
  · obtain ⟨_,hr⟩ := (m four).ranges (R.valid four) R.clear
    exact hr.richOut out (l four)


end ReelSet.Products

theorem Kit.roll [RichRecording] [Recording] [Stencil.Grading] [CanvasTheory]
    [C.Rational] [Catalyst C] (kit : Kit W)
    (v : StudioData W) (rich : Sep.Rich C) :
    ∃ t : ℕ → Starter W, GFrame.Inputs (fun n => (t n).framed.bench) := by
  obtain ⟨R, hp⟩ := kit
  obtain ⟨K,hK,records⟩ := rich
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine Initial.roll (liveδ_pos hK') (liveC_pos hK') (fun ε he => ?_)
  obtain ⟨δ,hδ,est⟩ := RichRecording.estimate hK (budget_pos hK' he) Bool Bool
  obtain ⟨m,approx⟩ := R.clear.uniform (R.valid four) hδ
  obtain ⟨n,hn,⟨r⟩,h⟩ := ((eventually_gt_atTop 0).and (records.and (est m))).exists
  obtain ⟨_,cue⟩ := hp.cue r (h r ((R.valid four).spans r.P) (approx r.P))
  exact cue.flash v hn hK' he

theorem casting_of_kit [RichRecording] [Recording] [Stencil.Grading] [CanvasTheory]
    [BorderTheory]
    (kit : ∀ {A : Env} [A.C.Full] {M : MarkAlg} (W : DSys M A.C A.scalars),
      W.TriangleEstimate → Kit W.d) :
    Casting where
  start rich W tri := (kit W tri).roll
    ⟨fun x => W.vol _ x.face x.width, BorderTheory.art W⟩ rich

end OAI.NumberTheory.BSD.C05.Initial
