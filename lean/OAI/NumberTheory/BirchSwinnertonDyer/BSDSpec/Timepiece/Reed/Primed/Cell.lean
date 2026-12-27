module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Primed.Encode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Tuned

/-! The arithmetic window system: lowering and tuned lengths. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Primed

open BSD Common.Hodge SharedCat P2 P3 Marker Jets
open _root_.CategoryTheory CategoryTheory Limits TopologicalSpace

/-- Settings for a system of unary windows. -/
structure Cell (_R : Realization) (p : Nat.Primes) where
  x : ℝ
  h : ℝ
  U : Clopens (PhasePlace p)
  nonempty : U ≠ ⊥

def allLevels : Levels := ⟨Set.univ, trivial, fun _ _ _ => trivial⟩

abbrev Idx := allLevels.Index

namespace Cell

variable {p : Nat.Primes} {R : Realization} [R.World] (B : Cell R p)

abbrev screen (m : ℕ) : Screen R p := ⟨B.x, m, B.h, B.U⟩

abbrev V (i : Idx) := (B.screen i.m).V i.D

def weight : ℝ := Real.log p.val *
  ((B.screen 1).sect.width * (Realization.bits p.val / R.b))

omit [R.World] in
lemma weight_pos : 0 < B.weight :=
  mul_pos (log_pos p) (mul_pos ((B.screen 1).sect.width_pos B.nonempty)
    (div_pos (Realization.bits_pos p p.prop.one_lt) R.b_pos))

lemma wt (m) : (B.screen m).wt = B.weight * m := by
  rw [Screen.wt, Screen.run, Theatre.run_weight, Screen.T, Realization.theatre_factor]
  change _ * ((B.screen 1).sect.width * (Realization.bits (p.val ^ m) / R.b)) = _
  rw [weight, Realization.bits, Realization.bits, Nat.cast_pow, Real.log_pow]
  ring

open CoeffMod Log

variable {l m n : ℕ}

abbrev base (d) :=
  ((B.screen 1).sheet d).obj (R.unary B.x)

abbrev changeCoeff (f : cyc (p.val ^ m) ⟶ cyc (p.val ^ n)) (d) :
    (B.screen m).V d ⟶ (B.screen n).V d :=
  (R.bitChange _ f).app (B.base d)

lemma change_short (f : cyc (p.val ^ m) ⟶ cyc (p.val ^ n)) {d e : ℝ} (h : e ≤ d) :
    (B.screen m).short h ≫ B.changeCoeff f e = B.changeCoeff f d ≫ (B.screen n).short h := by
  rw [← (B.screen m).map_move_short h, ← (B.screen n).map_move_short h]
  exact (R.bitChange _ f).naturality
    (((B.screen 1).sheet d).move ((B.screen 1).sheet e) (R.sWire B.x)).raw

abbrev red (h : n ≤ m) (d) :=
  B.changeCoeff (CoeffMod.cast (pow_dvd_pow p.val h)) d

lemma red_red (h : n ≤ m) (g : l ≤ n) (d) :
    B.red h d ≫ B.red g d = B.red (g.trans h) d := by
  apply Realization.TestCat.hom_ext
  let F := R.eval.flip.obj (B.base d)
  change F.map (CoeffMod.cast _) ≫ F.map (CoeffMod.cast _) = F.map (CoeffMod.cast _)
  rw [← F.map_comp, CoeffMod.cast_cast]

lemma red_id (m d) : B.red (le_refl m) d = 𝟙 _ := by
  apply Realization.TestCat.hom_ext
  change (R.eval.flip.obj _).map (CoeffMod.cast _) = 𝟙 _
  rw [CoeffMod.cast_rfl, CategoryTheory.Functor.map_id]

lemma red_ker (h : n ≤ m) (d) :
    kernelSubobject (B.red h d) =
      imageSubobject (p.val ^ n • 𝟙 ((B.screen m).V d)) := by
  apply R.ambient.injective
  rw [R.ambient_kernel, R.ambient_image, ← R.testIn_map (p.val ^ n • 𝟙 _),
    Functor.map_nsmul, CategoryTheory.Functor.map_id]
  let F := R.eval.flip.obj (B.base d)
  have e := (ShortComplex.exact_iff_image_eq_kernel _).mp
    ((seq_exact (pow_dvd_pow p.val h)).map F)
  change imageSubobject (F.map (p.val ^ n • 𝟙 _)) = _ at e
  erw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at e
  exact e.symm

local instance (h : n ≤ m) (d) : Epi (B.red h d) := by
  rw [← Realization.TestCat.epi_hom]
  change Epi ((R.eval.flip.obj _).map (CoeffMod.cast _))
  infer_instance

variable {i j k : Idx}

def lower (h : j ≤ i) : B.V i ⟶ B.V j :=
  B.red h.1 i.D ≫ (B.screen j.m).short h.2

lemma lower_here {d} (h : d ≤ i.D) :
    B.lower (j := i.atDepth d) (i := i) ⟨le_rfl,h⟩ = (B.screen i.m).short h := by
  change B.red (le_refl i.m) i.D ≫ (B.screen i.m).short h = _
  rw [red_id, Category.id_comp]

lemma short_id (m d) : (B.screen m).short (le_refl d) = 𝟙 _ := by
  simp [Screen.short, Run.short]

@[instance_reducible] def windows : Windows p (len : R.TestCat 2 → ℝ) allLevels where
  V := B.V
  lower := B.lower
  lower_id i := (B.lower_here (i := i) le_rfl).trans (B.short_id ..)
  lower_lower {i j k} h g := by
    have eq : (B.screen j.m).short h.2 ≫ B.red g.1 j.D =
        B.red g.1 i.D ≫ (B.screen k.m).short h.2 :=
      B.change_short ..
    rw [lower, lower, lower, Category.assoc, ← Category.assoc _ (B.red g.1 j.D), eq,
      Category.assoc (B.red g.1 i.D), ← Category.assoc, B.red_red]
    simp only [Screen.short, Run.short, Run.move_move]
  epi h := by rw [lower]; infer_instance
  red {i j} h eq := by
    obtain ⟨m,_,d⟩ := i
    obtain ⟨n,_,e⟩ := j
    change e = d at eq
    subst e
    change kernelSubobject (B.red h.1 d ≫ (B.screen n).short (le_refl d)) = _
    rw [B.short_id, Category.comp_id]
    exact B.red_ker ..
  weight := B.weight
  weight_pos := B.weight_pos
  length i := by
    rw [V, Screen.len_V, B.wt, mul_comm]
    rfl

lemma tail (i : Idx) (d) :
    B.windows.tail i d = (B.screen i.m).tail i.D d := by
  change kernelSubobject (B.lower (j := i.atDepth (min i.D d)) (i := i) ⟨le_rfl, min_le_left ..⟩) = _
  rw [B.lower_here (min_le_left ..)]
  refine ((B.screen i.m).tail_eq (min_le_left ..)).symm.trans ?_
  rcases le_total d i.D with h|h
  · rw [min_eq_right h]
  · rw [min_eq_left h, Screen.tail_D, Screen.tail_bot _ h]

open Subobject

omit [R.World] in
private lemma bit_follows [NeZero m] [NeZero n] (f : cyc m ⟶ cyc n) (D : R.Rect) (a : R.B.Privacy) :
    (R.bitField m D a).push ((R.bitChange _ f).app _) ≤ R.bitField n D a := by
  rw [push_le_iff_le_pull, ← R.ambient.le_iff_le, R.ambient_pull]
  unfold Realization.bitField
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
    ← pull_comp, R.bitChange_bitEmbed, pull_comp]
  exact pull_mono _ (Probe.Stone.Privacy.group_le_pull _)

lemma along_change (f : cyc (p.val ^ m) ⟶ cyc (p.val ^ n)) :
    (B.screen m).Along (T := B.screen n) (B.changeCoeff f) where
  short h := B.change_short f h
  jet d u c t := by
    refine push_le_iff_le_pull.mpr ((B.screen m).jet_induct fun q hq => ?_)
    let g : (B.screen m).wire.obj q ⟶ (B.screen n).wire.obj q :=
      (R.bitChange _ f).app ((R.unary B.x).obj q)
    have sq : (B.screen m).read d q ≫ B.changeCoeff f d = g ≫ (B.screen n).read d q := by
      rw [← (B.screen m).map_read hq, ← (B.screen n).map_read hq]
      exact (R.bitChange _ f).naturality (((B.screen m).sheet d).read (R.sWire B.x) q).raw
    rw [← push_le_iff_le_pull, ← push_comp, sq, push_comp]
    refine (push_mono _ ?_).trans (((B.screen n).regular u c).read_jet hq.below ..)
    exact bit_follows f (Box.single B.x q) (R.jetAt _ B.x (u.index c) t)

def stack : Stack (Cp p) Marker B.windows where
  width := pitch
  width_pos μ := μ.ori.aperture_pos
  cut i := film (B.screen i.m) i.D

lemma tuned : Tuned (tuning R) B.stack where
  cut T := {
    lower {i j} h := by
      change (film (B.screen i.m) i.D T).push
        (B.red h.1 i.D ≫ (B.screen j.m).short h.2) ≤ film (B.screen j.m) j.D T
      rw [push_comp]
      exact (push_mono _ ((B.along_change _).cut ori (stamp T) i.D)).trans
        ((B.screen j.m).short_image h.2 _).le
    onto {i j} h same := by
      obtain ⟨m,_,D⟩ := i
      obtain ⟨n,_,d⟩ := j
      change n = m at same
      subst n
      change (film (B.screen m) D T).push
        (B.red (le_refl m) D ≫ (B.screen m).short h.2) = film (B.screen m) d T
      rw [B.red_id, Category.id_comp]
      exact (B.screen m).short_image h.2 _
    through i := by rw [B.tail]; exact through _ _ _
  }
  tail i d := by rw [B.tail]; exact film_tail _ _ _
  lengths i F h := by
    change len ((B.screen i.m).V i.D) - size (F.inf (film (B.screen i.m) i.D)) =
      B.weight * i.m * bill (tuning R) pitch F
    rw [Screen.len_V, size_film _ _ _ h, B.wt]
    ring

lemma wide : Wide B.stack.width Set.univ := by
  intro cap
  obtain ⟨q,h⟩ := exists_rat_gt (max cap 0)
  obtain ⟨h,h0⟩ := max_lt_iff.mp h
  exact ⟨⟨q,by exact_mod_cast h0,0⟩, trivial, h⟩

/-- Full place sector at a prime. -/
def full (R : Realization) (p : Nat.Primes) (x h : ℝ) : Cell R p :=
  ⟨x,h,⊤,by
    intro he
    have hw : (Phase.of p ⟨0,1⟩).place ∈ (⊤ : Clopens (PhasePlace p)) := trivial
    rw [he] at hw
    exact hw⟩

end Cell
end Primed
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
