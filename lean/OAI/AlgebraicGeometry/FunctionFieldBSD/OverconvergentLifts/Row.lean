module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Ocean
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SyntomicCohomology.MV
public import OAI.AlgebraicGeometry.FunctionFieldBSD.SelmerFiltrations.Complete
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateAmbient

/-!
# Tails of Laurent series
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail

open OAI.NumberTheory.Transcendence La Depth Crystal LaurentSeries Function
open ModPower

variable (p : ℕ) [Fact p.Prime] {n : ℕ}

def digit (hn : 0 < n) : Wn p n →+* k p :=
  factor p (rW p) (by rw [(reduction_rW p).kill,zero_pow hn.ne'])

lemma digit_mk (hn : 0 < n) (x) :
    digit p hn (mk p n x) = rW p x := factor_mk ..

lemma digit_zero (hn : 0 < n) (x) :
    digit p hn x = 0 ↔ (p : Wn p n) ∣ x := by
  constructor
  · obtain ⟨x,rfl⟩ := mk_surjective p n x
    rw [digit_mk,(reduction_rW p).eq_zero]
    exact fun h => by simpa using map_dvd (mk p n) h
  · rintro ⟨x,rfl⟩
    rw [map_mul,map_natCast,(reduction_rW p).kill,zero_mul]

lemma drop_digit (x : Wn p (n+1)) :
    p ^ n • x = 0 → digit p (Nat.succ_pos n) x = 0 := by
  obtain ⟨x,rfl⟩ := mk_surjective p (n+1) x
  rw [← map_nsmul,mk_eq_zero,nsmul_eq_mul,Nat.cast_pow,pow_succ,
    digit_mk,(reduction_rW p).eq_zero]
  rintro ⟨y,h⟩
  exact ⟨y,((regular_W p).pow n).left (h.trans (mul_assoc ..))⟩

lemma drop_zero (x : Wn p (n+1)) :
    down p n.le_succ x = 0 ↔ p * x = 0 := by
  obtain ⟨x,rfl⟩ := mk_surjective p (n+1) x
  rw [down_mk,mk_eq_zero,← map_natCast (mk p (n+1)),← map_mul,mk_eq_zero,pow_succ']
  exact ⟨mul_dvd_mul_left _, fun ⟨y,h⟩ => ⟨y,(regular_W p).left (h.trans (mul_assoc ..))⟩⟩

def spread (n : ℕ) : ModPower p (Lf p) n →+* K (Wn p n) :=
  factor p (rLfn p n) (reduction_rLfn p n).powKill

lemma spread_mk (x : Lf p) : spread p n (mk p n x) = rLfn p n x := factor_mk ..

lemma spread_bij : Bijective (spread p n) :=
  (pow_reduce_iff _).mp (reduction_rLfn p n)

lemma spread_down {m : ℕ} (h : m ≤ n) (x : ModPower p (Lf p) n) :
    spread p m (down p h x) = Lmap (down p h) (spread p n x) := by
  obtain ⟨x,rfl⟩ := mk_surjective p n x
  rw [down_mk,spread_mk,spread_mk]
  revert x
  have := haus_pow (reduction_rLfn p m).powKill
  refine (CP.dense p).ext (by simp) (by simp) ?_
  intro x
  rw [rLfn_of,rLfn_of]
  ext
  simp [coeff_Lmap]

abbrev Bank (I : Type) (n : ℕ) := I → ModPower p (Lf p) n

variable {p} {I : Type}

def band (j : ℕ) : AddSubgroup (Bank p I n) where
  carrier := {x | ∀ i, HasOrder (spread p n (x i)) j}
  zero_mem' _ := by simp
  add_mem' h k i := by simpa using (h i).add (k i)
  neg_mem' h i := by simpa using (h i).neg

lemma mem_band {x : Bank p I n} {j} :
    x ∈ band j ↔ ∀ i, HasOrder (spread p n (x i)) j := Iff.rfl

lemma band_le {k j} (h : k ≤ j) : band (p := p) (n := n) (I := I) j ≤ band k :=
  fun _ hx i => (hx i).mono (by exact_mod_cast h)

lemma band_vmk (x : I → Lf p) {j} :
    vmk p n x ∈ band j ↔ ∀ i, HasOrder (rLfn p n (x i)) j := by simp [mem_band,spread_mk]

def row (j : ℤ) : Bank p I n →+ (I → Wn p n) :=
  .mk' (fun x i => (spread p n (x i)).coeff j) (by intros; funext; simp)

lemma row_vmk (j : ℤ) (x : I → Lf p) (i : I) :
    row j (vmk p n x) i = (rLfn p n (x i)).coeff j := by rw [← spread_mk]; rfl

lemma band_iff {x : Bank p I n} {j} :
    x ∈ band j ↔ ∀ i : ℤ, i < j → row i x = 0 := by
  rw [mem_band]
  simp only [hasOrder_iff]
  exact ⟨fun h i hi => funext (fun k => h k i hi),fun h k i hi => congrFun (h i hi) k⟩

lemma band_step {x : Bank p I n} {j} (hx : x ∈ band j) :
    x ∈ band (j+1) ↔ row j x = 0 := by
  rw [band_iff] at *
  refine ⟨fun h => h _ (by omega),fun h i hi => ?_⟩
  rcases lt_or_ge i j with e|e
  · exact hx i e
  · rwa [show i = j by omega]

lemma row_surj (j : ℕ) (z : I → Wn p n) :
    ∃ x ∈ band j, row j x = z := by
  choose x h using fun i => (spread_bij p).surjective (HahnSeries.single (j:ℤ) (z i))
  exact ⟨x,fun i => by rw [h]; exact hasOrder_single ..,funext fun i => by simp [row,h]⟩

lemma row_down {m : ℕ} (le : m ≤ n) (x : Bank p I n) (j : ℤ) :
    row j (vdown p le x) = down p le ∘ row j x := by
  funext i; simp [row,spread_down,coeff_Lmap]

lemma band_down {m : ℕ} (le : m ≤ n) {x : Bank p I n} {j} (hx : x ∈ band j) :
    vdown p le x ∈ band j := by
  rw [band_iff] at *
  intro i hi; rw [row_down,hx i hi]; funext; simp

lemma band_down_surj {m : ℕ} (le : m ≤ n) {x : Bank p I m} {j} (hx : x ∈ band j) :
    ∃ y ∈ band j, vdown p le y = x := by
  choose z hz e using fun i => (hx i).exists_mapHom (fun _ => down_surjective p le _)
  choose y h using fun i => (spread_bij p).surjective (z i)
  refine ⟨y,fun i => by rw [h]; exact hz i,funext fun i => (spread_bij p).injective ?_⟩
  rw [vdown_apply,spread_down,h,Lmap_eq,e]

lemma band_complete (p : ℕ) [Fact p.Prime] (I : Type) (n j : ℕ) :
    Complete (band (p := p) (I := I) (n := n)) j := by
  refine Complete.mono ?_ (Nat.zero_le _)
  refine ⟨fun _ _ => band_le (by omega),fun x hx => ?_,fun x hx => ?_⟩
  · funext i
    apply (spread_bij p).injective
    rw [Pi.zero_apply,map_zero]
    ext s; exact (hx (s.toNat+1) (by omega) i).coeff_eq_zero (by omega)
  · choose a ha using fun i =>
      MumfordTate.CForms.Detector.Tate.exists_chain_limit (fun n => spread p _ (x n i))
        (fun n => by simpa using hx n (by omega) i)
    choose b h using fun i => (spread_bij p).surjective (a i)
    exact ⟨b,fun n _ i => by simpa [h] using ha i n⟩

variable (p)

def spin : Bank p I n →+ Bank p I n := vmap p n (φLf p)

variable {p}

lemma row_spin (x : Bank p I n) (j : ℤ) :
    row j (spin p x) = φWn p n ∘ row j x := by
  obtain ⟨x,rfl⟩ := vmk_surjective p n x
  rw [spin,vmap_vmk]
  funext i; rw [comp_apply,row_vmk,row_vmk]
  change (rLfn p n (φLf p _)).coeff _ = _
  rw [rLfn_φ]
  exact coeff_Lmap ..

lemma band_spin {x : Bank p I n} {j} (hx : x ∈ band j) :
    spin p x ∈ band j := by
  rw [band_iff] at *
  intro i hi
  rw [row_spin,hx i hi]; funext; simp

lemma row_spin_iter (d : ℕ) (x : Bank p I n) (j : ℤ) :
    row j ((spin p)^[d] x) = (φWn p n)^[d] ∘ row j x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [iterate_succ_apply',row_spin,ih,iterate_succ']; rfl

lemma band_lang (d : ℕ) (hd : 0 < d) (j : ℕ) :
    ∀ y : Bank p I n, y ∈ band j → ∃ x ∈ band j, x - (spin p)^[d] x = y := by
  let a : Bank p I n →+ _ := AddMonoidHom.id _ - AddMonoidHom.mk' ((spin p)^[d]) (iterate_map_add _ _)
  have sp (k : ℕ) : Set.MapsTo (spin p (n:=n) (I:=I))
      (band (p := p) (n := n) (I := I) k) (band (p := p) (n := n) (I := I) k) := by
    intro _ h; exact band_spin h
  have mem (k) (x) (hx : x ∈ band k) : a x ∈ band k :=
    sub_mem hx ((sp k).iterate d hx)
  have e := band_complete p I n j
  refine e.onto e a (fun _ _ => mem _) ?_
  intro k _ y hy
  choose z h using fun i => lang_φWn p n d hd (row k y i)
  obtain ⟨x,hx,e⟩ := row_surj k z
  refine ⟨x,hx,(band_step (sub_mem hy (mem k x hx))).mpr ?_⟩
  change row k (y - (x - (spin p)^[d] x)) = 0
  rw [map_sub,map_sub,row_spin_iter,e,sub_eq_zero]
  exact (funext h).symm

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail
