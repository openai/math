module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Duet
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Trial

/-!
# Substituting test coefficients on a pair of gaps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Trial.Pass

open BKF

variable {p : ℕ} [Fact p.Prime] {H : ℝ} {Q : Trial p H}
  {S : Type*} [Ring S]
  {I J : Gap p} {i : ℤ} {u v : Light p →+* S} {act : Q.A →ₙ+* S}
  (h : Q.Pass I J i u v act)

abbrev duet := R.Double.pair u v h.uv

lemma comm (z : Duet p) (a : Q.A) : Commute (act a) (h.duet z) := by
  induction z using R.Double.induction with
  | left b => rw [duet,R.Double.pair_left]; exact h.left ..
  | right b => rw [duet,R.Double.pair_right]; exact h.right ..
  | add _ _ ih j => rw [map_add]; exact ih.add_right j
  | mul _ _ ih j => rw [map_mul]; exact ih.mul_right j

lemma gap : h.duet (Duet.gap I J) = act 1 := by
  rw [duet,Duet.gap,Duet.box,map_mul, R.Double.pair_left,R.Double.pair_right,h.one]

def Sync (z : Duet p) (a : Q.A) : Prop :=
  act a = h.duet z * act 1

variable {h} {z w : Duet p} {a b : Q.A}

lemma Sync.mul_eq (ha : h.Sync z a) (c : Q.A) :
    act (a * c) = h.duet z * act c := by
  rw [map_mul, ha, mul_assoc, ← map_mul, one_mul]

lemma Sync.mul (ha : h.Sync z a) (hb : h.Sync w b) : h.Sync (z*w) (a*b) := by
  rw [Sync, ha.mul_eq,hb,map_mul,mul_assoc]

lemma Sync.add (ha : h.Sync z a) (hb : h.Sync w b) : h.Sync (z+w) (a+b) := by
  rw [Sync,map_add,map_add,ha,hb,add_mul]

variable (h)

lemma sync_sum {ι : Type*} (s : Finset ι) {z : ι → Duet p} {a : ι → Q.A}
    (ha : ∀ i ∈ s, h.Sync (z i) (a i)) :
    h.Sync (∑ i ∈ s, z i) (∑ i ∈ s, a i) := by
  rw [Sync,map_sum,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl ha

lemma sync_int (n : ℤ) : h.Sync n n := by
  rw [Sync,map_intCast h.duet, ← zsmul_one (R := Q.A) n,map_zsmul,zsmul_eq_mul]

private lemma zone {I : Gap p} {f : Light p} {x : AinfC p} (hf : ∀ z ∈ I.zone, f z = x) :
    f * I.zone.ind = Light.const x * I.zone.ind := by
  classical
  ext1 z
  by_cases hz : z ∈ I.zone <;> simp [hz,hf]

lemma sync_x {f : Light p} {x : AinfC p} (hf : ∀ z ∈ I.zone, f z = x) :
    h.Sync (Duet.L f) (Q.T.x x) := by
  rw [Sync,duet,R.Double.pair_left,h.x,h.one,← mul_assoc,← mul_assoc,
    ← map_mul,← map_mul u f,zone hf]

lemma sync_y {f : Light p} {x : AinfC p} (hf : ∀ z ∈ J.zone, f z = phi p i x) :
    h.Sync (Duet.R f) (Q.T.y x) := by
  rw [Sync,duet,R.Double.pair_right,h.y,h.one,(h.uv ..).eq,
    ← mul_assoc,← mul_assoc,← map_mul,← map_mul v f,zone hf]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Trial.Pass
