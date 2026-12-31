module

import OAI.NumberTheory.Langlands.EN.FinitePiece
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Braid
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Catalyst
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials

/-!
# Rational grid for peel and transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab LatticeModifications Compression Filter Topology

variable {ι : Type} [Fintype ι] {H : Geo finiteKit} {d : Dial ι H} {w : ℝ}

variable {M : Lab finiteKit} {σ : V ι} {ε : ℝ}

structure Pasture (σ : V ι) where
  b : Box ι
  L : V ι ≃ₗ[ℝ] V ι
  chop : G ι Unit → G ι Unit

abbrev GG (ι : Type) := G ι Unit

def strain (σ : V ι) (x y : GG ι) := ‖scaled σ (x.1 - y.1)‖

lemma strain_dist (x y : GG ι) :
    strain σ x y = dist (scaled σ x.1) (scaled σ y.1) := by simp [strain, dist_eq_norm]

lemma strain_triangle (σ : V ι) (x y z : GG ι) :
    strain σ x z ≤ strain σ x y + strain σ y z := by
  simp_rw [strain_dist]
  exact dist_triangle ..

lemma strain_add (σ : V ι) (x x' y y' : GG ι) :
    strain σ (x+y) (x'+y') ≤ strain σ x x' + strain σ y y' := by
  simp_rw [strain_dist, Prod.fst_add, scaled_add]
  exact dist_add_add_le ..

lemma strain_comm (σ : V ι) (x y : GG ι) : strain σ x y = strain σ y x := by
  simp_rw [strain_dist]
  exact dist_comm ..

@[simp] lemma strain_self (σ : V ι) (x : GG ι) : strain σ x x = 0 := by simp [strain_dist]

namespace Pasture
variable (P : Pasture σ)

abbrev ground := grid (P.b.mesh σ) Unit
abbrev move := Compression.move P.L (AddEquiv.refl Unit)

def field : ML ι Unit := P.ground.comap P.move

omit [Fintype ι] in
lemma mem (x : GG ι) : x ∈ P.field ↔ P.move x ∈ P.ground := Iff.rfl

def noise (x : P.b.noise) := P.move.symm (P.b.point σ x,0)

lemma noise_mem (x : P.b.noise) : P.noise x ∈ P.field := by
  rw [mem, noise, AddEquiv.apply_symm_apply]
  exact mem_grid_iff.mpr (P.b.point_mem σ x)

structure Ready (ε : ℝ) : Prop where
  pos : ∀ i, 0 < σ i
  near : NearId σ P.L ε
  box : P.b.Good ε
  nonneg : 0 ≤ ε
  half : ε ≤ 1/2
  chopped (x) : P.chop x ∈ P.field
  cost (x) : strain σ (P.chop x) x ≤ ε

omit [Fintype ι] in
lemma push_le {J : ML ι Unit} :
    J.push P.L (.refl _) ≤ P.ground ↔ J ≤ P.field := by
  constructor
  · exact fun h _ hx => h ((ML.move_mem_push ..).mpr hx)
  · intro h x
    obtain ⟨y,rfl⟩ := P.move.surjective x
    exact fun e => h ((ML.move_mem_push ..).mp e)

end Pasture

lemma unscale (h : ∀ i, 0 < σ i) (x : V ι) :
    ‖x‖ ≤ ‖σ‖ * ‖scaled σ x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  apply le_trans _ (mul_le_mul (norm_le_pi_norm σ i) (norm_le_pi_norm (scaled σ x) i)
    (norm_nonneg _) (norm_nonneg _))
  rw [← norm_mul, scaled_apply, mul_div_cancel₀ _ (h i).ne']

theorem pastures {m : Msg ι Unit M} (hm : m.Valid) (he : 0 < ε) (hs : ε ≤ 1/2) :
    ∃ C, 0 ≤ C ∧ ∀ J : ML ι Unit, IsML J → ∃ P : Pasture m.σ,
      P.Ready ε ∧ P.b.Supports m.smooth ∧ J ≤ P.field ∧
      ∀ x, ‖(P.noise x).1‖ ≤ C := by
  obtain ⟨n,hn⟩ := (ev_big he).exists
  refine ⟨‖m.σ‖ * (2 * n.val), by positivity, ?_⟩
  intro J lj
  obtain ⟨r, ⟨L,k,j⟩,hr,bb,bε⟩ :=
    ((IsML.ev_near J hm.pos he).and
      ((ev_supports m.smooth).and ((ev_big (half_pos he)).and (ev_big he)))).exists
  let b := homBox ι r n
  let g := grain m.σ r
  let P : Pasture m.σ := ⟨b,L,fun x => (L.symm (snapV g (L x.1)),0)⟩
  have q x : L (P.chop x).1 = snapV g (L x.1) := L.apply_symm_apply _
  refine ⟨P,⟨hm.pos,k,fun _ => ⟨hn,bε⟩,he.le,hs,?_,?_⟩,hr n,P.push_le.mp j,?_⟩
  · intro x
    apply mem_grid_iff.mpr
    change L (P.chop x).1 ∈ net g
    rw [q]
    exact snapV_mem _ _
  · intro x
    have h := k.lower ((P.chop x).1 - x.1)
    rw [map_sub,q] at h
    have v := h.trans (snapV_close hm.pos (grain_pos hm.pos r) (half_pos he).le (grain_le hm.pos bb) _)
    unfold strain
    nlinarith [norm_nonneg (scaled m.σ ((P.chop x).1 - x.1))]
  · intro x
    apply (unscale hm.pos _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := k.lower (P.noise x).1
    rw [show L (P.noise x).1 = P.b.point m.σ x from L.apply_symm_apply _] at h
    have v := h.trans ((P.b.point_inside hm.pos x).scaled_le hm.pos
      (Nat.cast_nonneg n.val) (fun _ => le_rfl))
    nlinarith [norm_nonneg (scaled m.σ (P.noise x).1)]

namespace Pasture
variable {P : Pasture σ}

lemma Ready.norm_chop (h : P.Ready ε) (x : GG ι) :
    ‖(P.chop x).1‖ ≤ ‖σ‖ + ‖x.1‖ := by
  apply (norm_le_norm_sub_add _ x.1).trans
  exact add_le_add_left ((unscale h.pos _).trans (mul_le_of_le_one_right (norm_nonneg _)
    ((h.cost x).trans (h.half.trans (by norm_num))))) _

lemma Ready.models (h : P.Ready ε) {J : ML ι Unit} (lj : IsML J) (le : J ≤ P.field) :
    ∃ a : Catalyst ι Unit, a.Models (J.push P.L (.refl _)) P.ground :=
  Catalyst.exists_models (P.push_le.mpr le)
    (relIndex_grid_pos (P.b.mesh_pos h.pos) (P.push_le.mpr le))

lemma Ready.small_reps (h : P.Ready ε) {J : ML ι Unit} (lj : IsML J) (le : J ≤ P.field)
    {R : ℝ} (net : ∀ z : V ι, ∃ j ∈ J, dist z j.1 ≤ R) :
    ∃ (Z : Lab finiteKit) (r : Z → GG ι), Transversal J P.field r ∧ ∀ z, ‖(r z).1‖ ≤ R := by
  obtain ⟨a,k⟩ := h.models lj le
  let q := fun i => P.move.symm (k.rep i)
  have v : Transversal J P.field q := by
    apply k.transversal.map P.move.symm.toAddMonoidHom le
    · intro x hx
      change P.move (P.move.symm x) ∈ P.ground
      rwa [P.move.apply_symm_apply]
    · exact fun _ _ => (ML.mem_push _ _).symm
    · intro b hb
      exact ⟨P.move b,hb,(by simp)⟩
  choose j hj n using fun i => net (q i).1
  refine ⟨a.C.lab,fun i => q i - j i,v.congr (fun i => Cong.of_mem ?_),?_⟩
  · simpa using J.neg_mem (hj i)
  · intro i
    simpa [dist_eq_norm] using n i

variable (P)

omit [Fintype ι] in
lemma push_reps {Z} {J : ML ι Unit} {r : Z → GG ι} (k : Transversal J P.field r) :
    Transversal (J.push P.L (.refl _)) P.ground (P.move ∘ r) := by
  refine k.map P.move.toAddMonoidHom (P.push_le.mpr k.le) (fun _ h => h)
    (fun _ _ => ML.move_mem_push ..) ?_
  intro b
  obtain ⟨x,rfl⟩ := P.move.surjective b
  exact fun hx => ⟨x,hx,.refl _⟩

end Pasture

open FinLaw

def NearStrain (σ : V ι) {X : Type} [Finite X] [Nonempty X] (f g : X → GG ι) (e : ℝ) : Prop :=
  (unif X).expect (fun i => strain σ (g i) (f i)) ≤ e

namespace NearStrain

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {f g f' g' : X → GG ι} {e e' : ℝ}

lemma mono (h : NearStrain σ f g e) (he : e ≤ e') : NearStrain σ f g e' := h.trans he

lemma of_forall (h : ∀ i, strain σ (g i) (f i) ≤ e) : NearStrain σ f g e := by
  exact expect_le _ (fun i _ => h i)

lemma refl (σ : V ι) (f : X → GG ι) : NearStrain σ f f 0 := of_forall (by simp)

lemma symm (h : NearStrain σ f g e) : NearStrain σ g f e := by
  simpa [NearStrain,strain_comm] using h

lemma plus (h : NearStrain σ f g e) (h' : NearStrain σ f' g' e') :
    NearStrain σ (fun i => f i + f' i) (fun i => g i + g' i) (e+e') := by
  unfold NearStrain at *
  apply le_trans _ (add_le_add h h')
  rw [← expect_add]
  exact expect_mono _ (fun _ _ => strain_add ..)

lemma trans (h : NearStrain σ f g e) (h' : NearStrain σ g f' e') :
    NearStrain σ f f' (e+e') := by
  unfold NearStrain at *
  rw [add_comm]
  apply le_trans _ (add_le_add h' h)
  rw [← expect_add]
  exact expect_mono _ (fun _ _ => strain_triangle ..)

lemma pull (h : NearStrain σ f g e) (p : Y → X) (hp : (unif Y).map p = unif X) :
    NearStrain σ (fun i => f (p i)) (fun i => g (p i)) e := by
  unfold NearStrain at h
  rwa [← hp, expect_map] at h

lemma equiv (h : NearStrain σ f g e) (p : Y ≃ X) :
    NearStrain σ (fun i => f (p i)) (fun i => g (p i)) e :=
  h.pull p (map_unif_equiv p)

lemma pick {N : Lab finiteKit} {f g : M → GG ι} (h : NearStrain σ f g e) (p : Piece N M) :
    NearStrain σ (fun i => f (p i)) (fun i => g (p i)) e :=
  h.pull p p.map_unif

end NearStrain

structure Mend (m m' : Msg ι Unit M) (e : ℝ) : Prop where
  blur : m'.σ = m.σ
  smooth : m'.smooth = m.smooth
  near : NearStrain m.σ m.m m'.m e

lemma Mend.valid {m m' : Msg ι Unit M} {e : ℝ} (h : Mend m m' e) (k : m.Valid) :
    m'.Valid := by
  constructor
  · rw [h.blur]; exact k.pos
  · rw [h.smooth]; exact k.fair

lemma Mend.sew {N : Lab finiteKit} {m m' : Msg ι Unit M} {e e' : ℝ} (h : Mend m m' e)
    (p : Piece N M) {f g : p.rest → GG ι} (k : NearStrain m.σ f g e') :
    Mend (sew p m f) (sew p m' g) (e+e') := by
  refine ⟨h.blur,?_,(h.near.pick p).plus (k.pick p.compl)⟩
  simp [sew_smooth, Msg.pull,h.smooth]

namespace Pasture
variable (P : Pasture σ)

structure Hit (m : Msg ι Unit M) : Prop where
  blur : m.σ = σ
  supports : P.b.Supports m.smooth
  mem i : m.m i ∈ P.field

def dial (d : Dial ι H) : Dial ι H := {d with J := d.J.push P.L (.refl _)}

def post (m : Msg ι Unit M) := m.push P.L (.refl _)

abbrev stage (a : Catalyst ι Unit) : Stage ι Unit := ⟨a,P.b⟩

def inlay (d : Dial ι H) (a : Catalyst ι Unit) (m : Msg ι Unit M) :=
  (P.stage a).input (P.post m) (P.dial d).J d.t d.x

def finite (d : Dial ι H) (a : Catalyst ι Unit) (b : Braid) (m : Msg ι Unit b.Y) :=
  b.read H d.t (P.inlay d a m)

def Cover (d : Dial ι H) (a : Catalyst ι Unit) : Prop :=
  a.Covers P.ground (P.dial d).J

lemma dial_good (g : d.Good w) : (P.dial d).Good w :=
  ⟨g.geo,g.valid.push ..,g.caps⟩

omit [Fintype ι] in
lemma post_valid {m : Msg ι Unit M} (hm : m.Valid) : (P.post m).Valid :=
  ⟨hm.pos,hm.fair⟩

variable {P}

lemma Ready.cover (k : P.Ready ε) (g : d.Good w) (mem : d.J.J ≤ P.field) :
    ∃ a, P.Cover d a := by
  obtain ⟨a,h⟩ := k.models g.valid.lattice0 (d.J.J0_le.trans mem)
  exact ⟨a,h.covers (le_of_eq (Mark.push_J0 ..).symm) (P.push_le.mpr mem)⟩

omit [Fintype ι] in
lemma Hit.valid {m : Msg ι Unit M} (h : P.Hit m) {a} (c : P.Cover d a) :
    (P.stage a).Valid (P.post m) (P.dial d).J := by
  have k : (P.post m).σ = σ := h.blur
  refine ⟨?_,h.supports,?_⟩
  · rw [k]; exact c
  · rw [k]; exact h.mem

omit [Fintype ι] in
lemma Hit.sew {m : Msg ι Unit M} (h : P.Hit m) {N : Lab finiteKit} (p : Piece N M)
    {f : p.rest → GG ι} (hf : ∀ i, f i ∈ P.field) :
    P.Hit (sew p m f) := by
  refine ⟨h.blur,?_,fun _ => add_mem (h.mem _) (hf _)⟩
  rw [sew_smooth]
  exact (supports_pull _).mpr h.supports

end Pasture

def sleeve (ι : Type) (ε : ℝ) := realC * dimCost ι * ε ^ (1/16 : ℝ)

variable [RealAPI] {b : Braid} {m m' : Msg ι Unit b.Y} {e : ℝ}

lemma Dial.Good.mend (g : d.Good w) (probe : IsProbe H d.t b.Y (b.read H d.t))
    (hm : m.Valid) (h : Mend m m' e) :
    dist (d.YA b m) (d.YA b m') ≤ tug ι e * d.scale w := by
  rw [Dial.scale, ← mul_assoc]
  exact (RealAPI.laws.2 (g.ok hm) probe).message m' h.blur h.smooth
    (fun _ => Subsingleton.elim ..) h.near

namespace Pasture
variable {P : Pasture σ}

lemma Ready.approx (k : P.Ready ε) (g : d.Good w)
    (probe : IsProbe H d.t b.Y (b.read H d.t))
    (hm : m.Valid) (h : Mend m m' e) (hit : P.Hit m') {a} (c : P.Cover d a) :
    dist (d.YA b m) (P.finite d a b m') ≤ (tug ι e + sleeve ι ε) * d.scale w := by
  rw [add_mul]
  apply (dist_triangle _ (d.YA b m') _).trans
  refine add_le_add (g.mend probe hm h) ?_
  let t : Trial ι Unit b.Y := ⟨P.L,(P.post m').m,P.stage a⟩
  have ht : t.Good m' d.J ε := by
    refine ⟨hit.blur.symm ▸ k.near, ?_,fun _ => Subsingleton.elim ..,hit.valid c,k.box⟩
    intro i
    change ‖scaled _ (P.L _ - P.L _)‖ ≤ _
    simpa using k.nonneg
  rw [Dial.scale, ← mul_assoc]
  have h' := (RealAPI.laws.2 (g.ok (h.valid hm)) probe).trial k.nonneg k.half ht
  unfold finite inlay
  rw [Trial.input, show t.msg m' = P.post m' from rfl,
    show t.mark d.J = (P.dial d).J from rfl, show t.stage = P.stage a from rfl] at h'
  exact h'

end Pasture
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse
