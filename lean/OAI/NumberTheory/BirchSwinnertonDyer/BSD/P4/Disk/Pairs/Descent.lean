module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs.Pack

/-!
# A criterion to descend the lattice subsystem

Lift the change of basis from the ultrapower and improve the descent of a basis one digit
at a time.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.P4.Disk.Pairs

variable {C K : Type} [Field C] [Field K] {J : Type} (u : Ultrafilter J)
    (g : C →+* K) (V : ValuationSubring K)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

private def Low (A : MIso ι ι (W p K)) (n : ℕ) : Prop :=
  ∀ i j k, k < n → (A.val i j).coeff k ∈ Set.range g

private def Edge (A B : MIso ι ι (W p K)) (n : ℕ) : Prop :=
  ∀ i j k, k < n → (A.val i j).coeff k = (B.val i j).coeff k

variable (y : K →+* Up u K)
    (yg : ∀ x, y (g x) = diag u (g x))
    (yv : ∀ x ∈ V, y x ∈ upVal u V)
    (yl : ∀ x, y x ∈ Set.range (upMap u g))

include yg yl in
private lemma good (x : K) (s : J → K) (e : (s : Up u K) = y x) :
    ∀ᶠ i in u.toFilter, s i ∈ Set.range g ∧ (x ∈ Set.range g → x = s i) := by
  rcases yl x with ⟨⟨z⟩,h⟩
  refine ((Germ.coe_eq.mp (h.trans e.symm)).mono fun i hi => ⟨z i,hi⟩).and ?_
  rw [eventually_all]
  rintro ⟨x,rfl⟩
  exact Germ.coe_eq.mp ((e.trans (yg x)).symm)

private def Compare (A : MIso ι ι (W p K)) : Prop :=
  (A.map (wm (diag u))).SameLattice (wi (upVal u V)) (A.map (wm y))

include yg yl in
private lemma improve [CharP K p] (A : MIso ι ι (W p K)) (c : Compare u V y A)
    (n : ℕ) (h : Low g A n) :
    ∃ B, A.SameLattice (wi V) B ∧ Low g B (n+1) ∧ Edge A B n := by
  unfold Compare at c
  obtain ⟨T,hT,dT⟩ := packIso_integral u V _ c.descends
  let S k := A * T k
  have e : packIso u S = A.map (wm y) := by
    have eq : packIso u S = A.map (wm (diag u)) * packIso u T :=
      MIso.ext (pack_mul u (fun _ => A.val) (fun k => (T k).val))
    rw [eq, hT, MIso.mul_symm_mul]
  have t (i j : ι) (m : Fin (n+1)) :
      ∀ᶠ k in u.toFilter, ((S k).val i j).coeff m ∈ Set.range g ∧
        (m.val < n → (A.val i j).coeff m = ((S k).val i j).coeff m) :=
    (good u g y yg yl _ _ (congrArg (fun a => (a.val i j).coeff m) e)).mono fun _ ht =>
      ⟨ht.1, fun hm => ht.2 (h i j m hm)⟩
  obtain ⟨k,hk⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr (t i j)).exists
  exact ⟨S k, .of_mul A (dT k),
    fun i j m hm => (hk i j ⟨m,hm⟩).1,
    fun i j m hm => (hk i j ⟨m,by omega⟩).2 hm⟩

include yg yv yl in
private lemma sequence [CharP K p] (A : MIso ι ι (W p K)) (c : Compare u V y A) :
    ∃ B : ℕ → MIso ι ι (W p K), (∀ n, A.SameLattice (wi V) (B n)) ∧
      (∀ n, Low g (B n) n) ∧ ∀ n, Edge (B n) (B (n+1)) n := by
  unfold Compare at c
  let State (n : ℕ) := {B // A.SameLattice (wi V) B ∧ Low g B n}
  have step (n) (s : State n) : ∃ t : State (n+1), Edge s.val t.val n := by
    have x := sameW_map (V := upVal u V) (diag u) (fun z => (diag_mem u V z).mpr) s.property.1
    have z := sameW_map (V := upVal u V) y yv s.property.1
    have cs : Compare u V y s.val := (x.symm.trans c).trans z
    obtain ⟨B,e,h,l⟩ := improve u g V y yg yl _ cs n s.property.2
    exact ⟨⟨B,s.property.1.trans e,h⟩,l⟩
  let start : State 0 := ⟨A, .refl .., fun _ _ _ h => by omega⟩
  let s := Nat.rec (motive := State) start (fun n a => (step n a).choose)
  exact ⟨fun n => (s n).val, fun n => (s n).property.1, fun n => (s n).property.2,
    fun n => (step n (s n)).choose_spec⟩

include yg yv yl in
/-- Comparing a lattice with its image in an ultrapower suffices for descent. -/
lemma descend [CharP C p] (A : MIso ι ι (W p K))
    (c : (A.map (wm (diag u))).SameLattice (wi (upVal u V)) (A.map (wm y))) :
    ∃ B : MIso ι ι (W p C), A.SameLattice (wi V) (B.map (wm g)) := by
  have : CharP K p := charP_of_injective_ringHom g.injective _
  obtain ⟨B,b,low,edge⟩ := sequence u g V y yg yv yl A c
  let v := Ultrafilter.of (atTop : Filter ℕ)
  let f := (diag v).comp g
  have d : (packIso v B).Descends (wm f) := by
    apply descW_iso
    refine Matrix.Descends.of_entry fun i j => (mem_wm ..).mpr fun k => ?_
    obtain ⟨x,hx⟩ := low (k+1) i j k (by omega)
    refine ⟨x, Germ.coe_eq.mpr ((Ultrafilter.of_le _) ?_)⟩
    change ∀ᶠ n in atTop, g x = ((B n).val i j).coeff k
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact hx
    | succ n hn ih => exact ih.trans (edge n i j k (by omega))
  obtain ⟨B',h⟩ := d
  refine ⟨B', sameW_reflect (V := upVal v V) (diag v) (fun z => (diag_mem v V z).mp) ?_⟩
  rw [MIso.map_map, wm_comp, h, ← packIso_const]
  exact pack_same v V _ _ b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Pairs
