module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.E.Compare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskTag

/-!
# All vertices come from cusp tags
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open Auto

open E

variable {q : Nat.Primes} {U V : Level} {k l : Khat} {d : ℕ}

/-- Vertex attached to an integral tag. -/
@[no_expose]
def tag (q : Nat.Primes) (U : Level) (k : Khat) : Widget q (E U) :=
  Widget.of q (((Width.common U).choose_spec k).disk q)

lemma tag_apply (w : Width U (includeG k) d) (x : E U) :
    tag q U k x = ‖w.disk q x‖ :=
  (((Width.common U).choose_spec k).norm_eq w q x)

lemma tag_gauss (q : Nat.Primes) (U : Level) (k : Khat) :
    (tag q U k).Gauss (j U) := by
  rw [tag,Widget.gauss_of]
  exact Width.fresh _ q

lemma tag_same (h : (includeG k)⁻¹ * includeG l ∈ U.sub) :
    tag q U k = tag q U l := by
  obtain ⟨n,w⟩ := Width.common U
  refine Widget.ext (fun x => ?_)
  rw [tag_apply (w k),tag_apply (w l)]
  congr 1
  exact (w k).equal_disk (by rw [eval_same _ h]; exact (w l).disk_q q x)

lemma Width.shift {t g : G} (w : Width V t d) (h : Shift U V g) :
    Width U (t*g) d :=
  ⟨w.pos,fun f => by simpa using w.periodic (E.shift _ h f)⟩

lemma Width.disk_shift {t g : G} (w : Width V t d) (h : Shift U V g)
    (q : Nat.Primes) (x : E U) :
    w.disk q (E.shift _ h x) = (w.shift h).disk q x :=
  w.equal_disk (by rw [eval_shift]; exact (w.shift h).disk_q q x)

lemma tag_shift (h : Shift U V (includeG l)) (x : E U) :
    tag q V k (shift _ h x) = tag q U (k*l) x := by
  obtain ⟨n,w⟩ := Width.common V
  have w' : Width U (includeG (k*l)) n := by rw [map_mul]; exact (w k).shift h
  rw [tag_apply (w k),tag_apply w']
  congr 1
  exact (w k).equal_disk (by rw [eval_shift,← map_mul]; exact w'.disk_q q x)

lemma tag_pull (h : U ≤ V) (x : E V) :
    tag q U k (pull h x) = tag q V k x := by
  obtain ⟨n,w⟩ := Width.common U
  rw [tag_apply (w k),tag_apply ((w k).mono h),Width.disk_pull]

lemma tag_deck (h : includeG l ∈ Subgroup.normalizer U.sub) (x : E U) :
    tag q U k (deck _ h x) = tag q U (k*l) x := by
  rw [deck_eq_shift,tag_shift]

lemma Widget.Gauss.exists_tag {v : Widget q (E U)} (hv : v.Gauss (j U)) :
    ∃ k, v = tag q U k := by
  obtain ⟨N,hN,le⟩ := U.exists_principal_le
  have : NeZero N := ⟨hN⟩
  let V := Level.principal N
  obtain ⟨n,k,hr⟩ := tags U
  obtain ⟨i,rfl⟩ := widget_conjugate le_top le_top hr
    (fun i => shift_smaller le (V.top_le_normalizer (hr.mem i)))
    v (tag q V 1) (widget_over hv (tag_gauss _ _ _))
  exact ⟨k i, Widget.ext (by intro x; rw [Widget.comap_apply,tag_shift,one_mul])⟩

lemma tag_value (q : Nat.Primes) (k : Khat) (x : E U) :
    ∃ c : ℂ, ‖atPlace q c‖ = tag q U k x := by
  obtain ⟨n,w⟩ := Width.common U
  obtain ⟨a,ha⟩ := DiskFrac.level ((w k).disk q x)
  obtain ⟨c,rfl⟩ := (atPlace q).surjective a
  exact ⟨c,by rw [ha,tag_apply (w k)]⟩

/-! ### Residue computations

These will be used to analyze the tag vertices.
-/

open PowerSeries in
lemma coeff_qpow {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (f : R⟦X⟧) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then (coeff (n/p) f)^p else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : CharP R⟦X⟧ p := ⟨fun m => by
    rw [← map_natCast (C (R := R)),← map_zero C,C_injective.eq_iff,CharP.cast_eq_zero_iff R p]⟩
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn, coeff_zero_eq_constantCoeff]
    conv_lhs => rw [eq_shift_mul_X_add_const f]
    rw [add_pow_char,mul_pow,mul_comm, ← map_pow, map_add, coeff_C, _root_.ite_eq_right hn, add_zero]
    by_cases le : p ≤ n
    · obtain ⟨a,rfl⟩ : ∃ a, n = a + p := ⟨n-p,(Nat.sub_add_cancel le).symm⟩
      rw [coeff_X_pow_mul, ih a (by omega), coeff_mk,Nat.add_div_right _ hp]
      simp
    · have hv : ¬ p ∣ n := fun h => le (Nat.le_of_dvd (by omega) h)
      rw [coeff_X_pow_mul',_root_.ite_eq_right le,_root_.ite_eq_right hv]

namespace DiskFrac

local notation "ι" => algebraMap (Disk q) (DiskFrac q)

/-- To prove a multiplicative operation preserves specified reductions
up to powers, check it on the positive elements of Disk. -/
private lemma reduction (f : DiskFrac q → DiskFrac q) (m : ℕ)
    (div : ∀ x y, f (x/y) = f x / f y)
    (h : ∀ x : Disk q, ‖x‖ ≤ 1 → ‖(ι x)^m - f (ι x)‖ < 1)
    {z a} (hz : Red z a) :
    Red (f z) (a^m) := by
  obtain ⟨x,y,rfl,hy⟩ := divide_pos hz.le
  have eq := hz.unique ((resLaur_red x).div (resLaur_red y)
    ((resLaur_red y).norm_iff.mp hy)) rfl
  rw [eq,div,div_pow]
  have step (x : DiskPos q) : Red (f (algebraMap _ _ x)) ((resLaur.symm (DiskPos.side x))^m) := by
    apply ((resLaur_red x).pow m).congr
    rw [IsScalarTower.algebraMap_apply _ (Disk q)]
    exact h _ x.norm_le_one
  exact (step x).div (step y) (pow_ne_zero _ ((resLaur_red y).norm_iff.mp hy))

lemma red_rotate {z : DiskFrac q} {a} (hz : Red z a)
    (c : ℂˣ) (hc : Red (atPlace q c) 1) :
    Red (rotate c hc.le z) a := by
  rw [←pow_one a]
  apply reduction _ _ (map_div₀ _) _ hz
  intro x hx
  rw [rotate_disk,pow_one,←map_sub,norm_disk]
  apply Disk.norm_lt.mpr
  intro i
  rw [map_sub,Disk.coeff_rotate]
  have d := red_self ((Disk.norm_coeff_le x i).trans hx)
  exact (d.close (d.mul (hc.pow i))).mpr (by simp)

private lemma pos_coeff (x : DiskPos q) (i : ℕ) :
    Red (Disk.coeff i (algebraMap _ (Disk q) x))
      (PowerSeries.coeff i (DiskPos.side x)) := by
  rw [DiskPos.coeff_toDisk,DiskPos.coeff_side]
  exact red_int _

lemma red_dilate_frob {z : DiskFrac q} {a} (hz : Red z a) :
    Red (dilate q.val (Fq q • z)) (a ^ q.val) := by
  refine reduction (fun z => dilate q.val (Fq q • z)) _ ?_ ?_ hz
  · intro x y
    simp only [div_eq_mul_inv,smul_mul', smul_inv'',map_mul,map_inv₀]
  intro x hx
  rw [gq_disk,dilate_disk,←map_pow,←map_sub,norm_disk]
  obtain ⟨u,rfl⟩ := DiskPos.range.mpr hx
  apply Disk.norm_lt.mpr
  intro i
  rw [map_sub,← map_pow, Disk.coeff_dilate]
  suffices Red (if q.val ∣ i then
      Disk.coeff (i / q.val) (Fq q • algebraMap _ (Disk q) u) else 0)
      (PowerSeries.coeff i (DiskPos.side (u ^ q.val))) from
    ((pos_coeff (u ^ q.val) i).close this).mpr rfl
  rw [map_pow, coeff_qpow]
  split
  · rw [Disk.coeff_gq,← kq.smul_Fq]
    exact (pos_coeff _ _).gq _
  · exact Red.zero

lemma red_inertia {z : DiskFrac q} {a} (hz : Red z a)
    {τ : Gq q} (hτ : τ ∈ Iq q) :
    Red (τ • z) a :=
  ⟨by rw [norm_gq]; exact hz.le, by rw [red_Iq hτ,hz.eq]⟩

end DiskFrac

lemma qroot_red {x : Cp q} (h : x ^ q.val = 1) : Red x 1 := by
  have hx : ‖x‖ ≤ 1 := by
    by_contra! g
    exact (one_lt_pow₀ g (NeZero.ne q.val)).ne (by rw [←norm_pow,h,norm_one])
  have e := ((red_self hx).pow q.val).unique Red.one h
  have eq : red x = 1 :=
    (frobenius (kq q) q.val).injective (by rwa [map_one,frobenius_def])
  exact ⟨hx,eq⟩

lemma qzeta_red {c : ℂ} (h : c ^ q.val = 1) :
    Red (atPlace q c) 1 :=
  qroot_red (by rw [←map_pow,h,map_one])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
