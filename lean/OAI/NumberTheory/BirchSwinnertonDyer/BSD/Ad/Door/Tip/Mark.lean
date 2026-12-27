module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Qexp
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UniversalCover
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Marking near a tip

`Tip.mark` lifts over `qexp` to the universal cover based at `Tip.base`.
`Tip.turn` is one positive loop (deck action carries mark over z to mark over z+1).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tip
open BSD.Common.TruncPath Path.Homotopic.Quotient Topology
open scoped unitInterval

variable {U : Set ℂ} (t : Tip U)

instance : SimplyConnectedSpace t.half := by
  let := t.convex_half.contractibleSpace ⟨t.zbase, t.zbase_mem⟩
  infer_instance

instance : LocallyPathConnectedSpace t.half := t.convex_half.locallyPathConnectedSpace

def chart : C(t.half, U) :=
  ⟨fun z => ⟨qexp z, t.mem z.2⟩, by fun_prop⟩

def ar (z : t.half) : Arc t.base (t.chart z) :=
  let p : Path (⟨t.zbase,t.zbase_mem⟩ : t.half) z := PathConnectedSpace.somePath _ _
  (Path.Homotopic.Quotient.mk p).map t.chart

lemma ar_eq (z : t.half) (p : Arc (⟨t.zbase,t.zbase_mem⟩ : t.half) z) :
    t.ar z = p.map t.chart := by
  unfold ar
  exact congrArg (fun a => map a t.chart) (Subsingleton.elim _ p)

lemma ar_trans (z w : t.half) (p : Arc z w) :
    (t.ar z).trans (p.map t.chart) = t.ar w := by
  let r : Arc (⟨t.zbase,t.zbase_mem⟩ : t.half) z := .mk (PathConnectedSpace.somePath _ _)
  rw [t.ar_eq z r, t.ar_eq w (r.trans p)]
  exact (map_trans ..).symm

open Classical in
def mark (z : ℂ) : Univ t.base :=
  if h : z ∈ t.half then ⟨_, t.ar ⟨z,h⟩⟩ else ⟨_, .refl _⟩

lemma mark_eq {z} (hz : z ∈ t.half) :
    t.mark z = ⟨_,t.ar ⟨z,hz⟩⟩ := _root_.dite_eq_left hz

lemma proj_mark {z : ℂ} (hz : t.floor < z.im) :
    ((t.mark z).proj : ℂ) = qexp z := by rw [t.mark_eq hz]; rfl

lemma continuousOn_mark : ContinuousOn t.mark t.half := by
  apply _root_.continuousOn_iff_continuous_domRestrict.mpr
  refine (Univ.lift_continuous t.chart t.ar t.ar_trans).congr ?_
  exact fun z => (t.mark_eq z.2).symm

lemma continuousAt_mark {z : ℂ} (hz : t.floor < z.im) : ContinuousAt t.mark z :=
  t.continuousOn_mark.continuousAt (t.open_half.mem_nhds hz)

lemma mark_path {z : ℂ} {x : U} (p : Path t.zbase z)
    (hp : ∀ s, p s ∈ t.half) (w : Path t.base x) (hw : ∀ s, (w s : ℂ) = qexp (p s)) :
    t.mark z = ⟨x,.mk w⟩ := by
  have hz : z ∈ t.half := by simpa using hp 1
  have hx : x = t.chart ⟨z,hz⟩ := Subtype.ext (show (x:ℂ) = qexp z by simpa using hw 1)
  subst x
  let p' : Path (⟨t.zbase,t.zbase_mem⟩ : t.half) ⟨z,hz⟩ :=
    ⟨⟨_,p.continuous.subtype_mk hp⟩, Subtype.ext p.source, Subtype.ext p.target⟩
  have e : w = p'.map t.chart.continuous :=
    Path.ext (funext fun s => Subtype.ext (hw s))
  rw [e,t.mark_eq hz,t.ar_eq ⟨z,hz⟩ (.mk p')]
  rfl

lemma mark_zbase : t.mark t.zbase = ⟨_, .refl _⟩ :=
  t.mark_path (.refl _) (fun _ => t.zbase_mem) (.refl _) (fun _ => rfl)

lemma exists_path {z : ℂ} (hz : t.floor < z.im) :
    ∃ (p : Path t.zbase z) (x : U) (w : Path t.base x),
      (∀ s, p s ∈ t.half) ∧ (∀ s, (w s : ℂ) = qexp (p s)) :=
  let p := PathConnectedSpace.somePath (⟨t.zbase,t.zbase_mem⟩ : t.half) ⟨z,hz⟩
  ⟨p.map continuous_subtype_val, _, p.map t.chart.continuous, fun s => (p s).2, fun _ => rfl⟩

lemma zbase_add_mem (x : ℝ) : t.zbase + x ∈ t.half := by
  change _ < (t.zbase + x).im
  simpa using t.zbase_lt

def stepPath (x : ℝ) : Path t.zbase (t.zbase + x) :=
  ⟨⟨fun s => t.zbase + ↑((s:ℝ)*x), by fun_prop⟩, by simp, by simp⟩

def turns (n : ℤ) : Path t.base t.base where
  toFun s := ⟨qexp (t.zbase + ↑((s:ℝ)*(n:ℝ))),
    t.mem (z := t.zbase + ↑((s:ℝ)*(n:ℝ))) (t.zbase_add_mem ((s:ℝ)*(n:ℝ)))⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [coe_base]
  target' := by ext; simp [coe_base]

lemma turns_apply (n : ℤ) (s : I) :
    (t.turns n s : ℂ) = qexp (t.zbase + (s:ℝ)*n) := by simp [turns]

def turn : Loop t.base := Loop.arc.symm (.mk (t.turns 1))

lemma mark_add_one {z : ℂ} (hz : t.floor < z.im) :
    t.mark (z+1) = t.turn • t.mark z := by
  obtain ⟨p,x,w,hp,hw⟩ := t.exists_path hz
  let f : ℂ → ℂ := fun u => u + ((1:ℝ):ℂ)
  have cf : Continuous f := by unfold f; fun_prop
  suffices h : t.mark (f z) = ⟨x,.mk ((t.turns 1).trans w)⟩ by
    rw [show z+1 = f z by simp [f], h, t.mark_path p hp w hw]
    rfl
  apply t.mark_path ((t.stepPath 1).trans (p.map cf))
  · intro s
    rw [Path.trans_apply]
    split
    · exact t.zbase_add_mem _
    · simpa [half, f] using hp _
  · intro s
    rw [Path.trans_apply, Path.trans_apply]
    split
    · simp [turns_apply, stepPath]
    · rw [hw]; simp [f]

lemma mark_add_int {z : ℂ} (hz : t.floor < z.im) (n : ℤ) :
    t.mark (z + n) = (t.turn ^ n) • t.mark z := by
  have hz' (m : ℤ) : t.floor < (z+m).im := by simpa
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, t.mark_add_one (hz' _), ih,
      add_comm (n:ℤ) 1, zpow_add, zpow_one, mul_smul]
  | pred n ih =>
    have e := t.mark_add_one (hz' (-↑n-1))
    rw [show z+((-↑n-1:ℤ):ℂ)+1 = z+((-↑n:ℤ):ℂ) by push_cast; ring, ih] at e
    rw [show t.turn ^ (-(n:ℤ)-1) = t.turn⁻¹ * t.turn^(-(n:ℤ)) by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one], mul_smul, e, inv_smul_smul]

lemma mark_add_nat {z : ℂ} (hz : t.floor < z.im) (n : ℕ) :
    t.mark (z+n) = (t.turn ^ n) • t.mark z := by simpa using t.mark_add_int hz n

lemma turns_arc (n : ℤ) :
    Path.Homotopic.Quotient.mk (t.turns n) = Loop.arc (t.turn ^ n) := by
  have h := t.mark_path (t.stepPath n) (fun _ => t.zbase_add_mem _) (t.turns n) (fun _ => rfl)
  rw [Complex.ofReal_intCast, t.mark_add_int t.zbase_lt, t.mark_zbase,
    Univ.smul_mk, smul_def, trans_refl] at h
  exact eq_of_heq (Univ.mk.inj h.symm).2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Tip
