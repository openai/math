module

public import OAI.NumberTheory.EllipticRank.Inv.API.Tape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P Q : Ports} {c d : Ctx α}

namespace Ctx

theorem reveals_prod (c d : Ctx α) (s : c.I → ℝ) (t : d.I → ℝ) :
    (c.prod d).reveals (P := P) (Sum.elim s t) =
    (c.reveals s).pull Prod.fst + (d.reveals t).pull Prod.snd := by
  unfold reveals
  rw [Test.sum_pull,Test.sum_pull]
  exact Fintype.sum_sum_type _

theorem reveals_mono {s t : c.I → ℝ} (l : ∀ i, s i ≤ t i) :
    c.reveals (P := P) s ≤ c.reveals t :=
  Test.sum_le.mpr fun i _ =>
    (Test.exact_mono (l i)).trans (Test.le_total (fun j => Test.exact (t j) (c.sym j)) i)

theorem exact_rev (c : Ctx α) (a : ℝ) :
    Test.exact a id ≤ c.reveals (P := P) (fun _ => a) := by
  refine Test.exact_le.mpr fun x y h => ?_
  apply c.symbols.injective
  funext i
  exact h.eq (Test.le_total (fun j => Test.exact a (c.sym j)) i)

theorem rev_exact (c : Ctx α) (a : ℝ) :
    c.reveals (P := P) (fun _ => a) ≤ Test.exact a id :=
  Test.sum_le.mpr fun i _ => Test.exact_le.mpr fun _ _ h =>
    congrArg (c.sym i) (h.eq (f := id) le_rfl)

end Ctx
namespace Tape

theorem prod_scene (x : Tape c P) (y : Tape d P) :
    (x.prod y).scene = x.scene.pull Prod.fst + y.scene.pull Prod.snd := by
  change (c.prod d).reveals (Sum.elim x.s y.s) +
    (x.t.pull Prod.fst + y.t.pull Prod.snd) = (c.reveals x.s + x.t).pull Prod.fst +
      (d.reveals y.s + y.t).pull Prod.snd
  rw [Ctx.reveals_prod, Test.add_pull, Test.add_pull]
  exact add_add_add_comm ..

theorem prod_mono {x x' : Tape c P} {y y' : Tape d P}
    (h : x.scene ≤ x'.scene) (k : y.scene ≤ y'.scene) :
    (x.prod y).scene ≤ (x'.prod y').scene := by
  rw [prod_scene,prod_scene,Test.add_le]
  exact ⟨(Test.pull_mono h _).trans Test.fst_le,
    (Test.pull_mono k _).trans Test.snd_le⟩

theorem prod_stitch {x z : Tape c P} {y : Tape c Q}
    {x' z' : Tape d P} {y' : Tape d Q}
    (h : x.scene.Stitch y.scene z.scene)
    (k : x'.scene.Stitch y'.scene z'.scene) :
    (x.prod x').scene.Stitch (y.prod y').scene (z.prod z').scene := by
  rw [prod_scene,prod_scene,prod_scene]
  exact ((h.pull Prod.fst).up Test.fst_le Test.fst_le).add
    ((k.pull Prod.snd).up Test.snd_le Test.snd_le)

theorem blank_scene (c : Ctx α) (s : c.I → ℝ) :
    (blank c s : Tape c P).scene = c.reveals s := add_zero _

variable (c)

theorem step_scene (a : ℝ) :
    (step c a : Tape c P).scene = c.reveals (fun _ => a) :=
  blank_scene ..

variable {X : Type}

theorem step_read (a : ℝ) (f : c.Ω → X) :
    Test.exact a f ≤ (step c a : Tape c P).scene := by
  rw [step_scene]
  exact Test.exact_le.mpr fun _ _ h => congrArg f (h.eq (c.exact_rev a))

theorem step_le (a : ℝ) :
    (step c a : Tape c P).scene ≤ Test.exact a id := by
  rw [step_scene]
  exact c.rev_exact a

theorem zero_read (f : c.Ω → X) :
    Test.exact 0 f ≤ (0 : Tape c P).scene :=
  step_read ..

theorem tap_read (a : ℝ) (f : c.Ω → X) :
    Test.exact a f ≤ (tap c a f : Tape c P).scene :=
  Test.snd_le

theorem tap_scene (a : ℝ) (f : c.Ω → X) :
    (tap c a f : Tape c P).scene = (0 : Tape c P).scene + Test.exact a f :=
  congrArg (· + _) (step_scene c 0).symm

theorem zero_le_tap (a : ℝ) (f : c.Ω → X) :
    (0 : Tape c P).scene ≤ (tap c a f : Tape c P).scene := by
  rw [tap_scene]; exact Test.fst_le

theorem step_stitch (a b e : ℝ) (he : e ≤ a+b) :
    (step c a : Tape c P).scene.Stitch (step c b : Tape c Q).scene
      (step c e : Tape c P).scene :=
  (Test.Stitch.tap a b (step_read c a id) (step_read c b id) he).down (step_le c e)

variable {c}

theorem stitch_zero (x : Tape c P) :
    x.scene.Stitch (0 : Tape c Q).scene x.scene :=
  Test.Stitch.left le_rfl fun _ _ => zero_read ..

-- Cold probes impossible; stitch arbitrary on right

theorem zero_stitch (y : Tape c Clock.dry) :
    (0 : Tape c Clock.dry).scene.Stitch y.scene y.scene := by
  refine Test.Stitch.of_mem ?_
  rintro ⟨a, X|p, f⟩ h
  · exact Test.Stitch.tap 0 a (zero_read c _) (Test.singleton_le.mpr (Test.can_of_mem h))
      (by rw [zero_add])
  · exact PEmpty.elim p

theorem tap_stitch (a : ℝ) (f : c.Ω → X) :
    (0 : Tape c P).scene.Stitch (tap c a f : Tape c Q).scene
      (tap c a f : Tape c P).scene := by
  have h := (stitch_zero (0 : Tape c P)).up (Q := Q) le_rfl (zero_le_tap c a f)
  exact (h.add (Test.Stitch.tap 0 a (zero_read c f) (tap_read c a f)
    (zero_add a).symm.le)).down (tap_scene ..).le

theorem clamp_lower {x : Tape c P} {a : ℝ} (hx : x.block.Clamp a) :
    (step c (-a) : Tape c P).scene ≤ x.scene := by
  rw [step_scene]
  exact (Ctx.reveals_mono (fun i => (abs_le.mp (hx.1 i)).1)).trans Test.fst_le

theorem clamp_upper {x : Tape c P} {a : ℝ} (hx : x.block.Clamp a) :
    x.scene ≤ (step c a : Tape c P).scene := by
  refine Test.add_le.mpr ⟨?_, ?_⟩
  · rw [step_scene]; exact Ctx.reveals_mono fun i => (abs_le.mp (hx.1 i)).2
  · rw [← Test.pull_id x.t]
    exact Test.Bounded.pull_le hx.2 (Test.exact_le.mp (step_read c a id))

end Tape
end OAI.NumberTheory.EllipticRank.Gems
