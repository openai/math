module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.HCompose
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Prim
public import Mathlib.Data.Int.Interval

/-!
# Small signed arithmetic
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω α : Type} [View α] {b : ℕ}

@[expose] def partsZ (z : ℤ) := (z.toNat, (-z).toNat)

lemma partsZ_inj : Function.Injective partsZ := by
  intro a b he
  obtain ⟨_,_⟩ := Prod.mk.inj he; omega

lemma Wired.partsZ : Wired partsZ :=
  Wired.comap _ partsZ_inj

lemma Wired.int_neg : Wired (fun z : ℤ => -z) := by
  refine Wired.of_comap _ partsZ_inj ?_
  simp only [BSD.Flat.Dim.partsZ,neg_neg]
  exact partsZ.snd.pair partsZ.fst

lemma Wired.nat_int : Wired (fun x : ℕ => (x : ℤ)) := by
  refine Wired.of_comap _ partsZ_inj ?_
  simp [BSD.Flat.Dim.partsZ]
  exact Wired.id.pair (Wired.const _)

lemma Fits.int {x : Ω → ℤ} (h : ∀ ω, (x ω).natAbs < 2^b) :
    Fits (b+b) x := by
  refine Fits.of_comap _ partsZ_inj ?_
  refine (Fits.nat ?_).pair (Fits.nat ?_) <;> intro ω <;> have := h ω <;> omega

lemma Honors.int_of_nats {x y : Ω → ℕ} (hx : ∀ ω, x ω < 2^b) (hy : ∀ ω, y ω < 2^b) :
    Honors (128*(b+1)) (fun ω ↦ (x ω,y ω)) (fun a ↦ (a.1 : ℤ) - a.2) := by
  refine of_comap _ partsZ_inj ?_
  refine (((Honors.nat_sub hx hy).pair <| Honors.pre _ (Wired.id.snd.pair Wired.id.fst)
    (Honors.nat_sub hy hx)).mono (by omega)).congr ?_
  intro a
  simp [partsZ]

lemma Honors.int_add {x y : Ω → ℤ}
    (hx : ∀ ω, (x ω).natAbs < 2^b) (hy : ∀ ω, (y ω).natAbs < 2^b) :
    Honors (512*(b+1)) (fun ω ↦ (x ω,y ω)) (fun a ↦ a.1 + a.2) := by
  let wp := (Wired.partsZ.fst.comp Wired.id.fst).pair (Wired.partsZ.fst.comp Wired.id.snd)
  let wn := (Wired.partsZ.snd.comp Wired.id.fst).pair (Wired.partsZ.snd.comp Wired.id.snd)
  refine ((((Honors.pre _ wp <| Honors.nat_add (b := b) ?_ ?_).pair
    (Honors.pre _ wn <| Honors.nat_add (b := b) ?_ ?_)).trans
      (Honors.int_of_nats (b := b+1) ?_ ?_)).mono (by omega)).congr ?_
  case refine_7 =>
    intro a
    dsimp [partsZ]
    omega
  all_goals
    intro ω
    simp only [pow_succ, partsZ]
    have := hx ω; have := hy ω
    omega

lemma Box.fin_le {n : ℕ} (h : n ≤ 2^b) : Box (256*(b+1)) (Fin n) := by
  refine ⟨(Thin.fin h).mono (by omega), ?_⟩
  have test : Runs (64*(b+2)) (fun i : Fin (2^b) ↦ decide (i.val < n)) := by
    refine (Honors.pre id (Wired.finVal.pair (Wired.const n))
      (Honors.nat_lt (b := b+1) ?_ ?_)).reads
    all_goals
      intro i
      have : 0 < 2^b := Nat.two_pow_pos _
      simp only [id_eq,pow_succ]
      omega
  let e : {i : Fin (2^b) // i.val < n} ≃ Fin n :=
    ⟨fun i ↦ ⟨i.1,i.2⟩, fun i ↦ ⟨i.castLE h, i.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine (((Box.fin b).easy.restrict_runs test).reindex e ?_).mono (by omega)
  refine Wired.of_finVal ?_
  change Wired (fun i : {i : Fin (2^b) // i.val < n} ↦ i.1.val)
  exact Wired.finVal.comp (Wired.comap Subtype.val Subtype.val_injective)

lemma Box.intIcc {n : ℕ} (h : n < 2^b) :
    Box (1024*(b+1)) (Set.Icc (-(n:ℤ)) (n:ℤ)) := by
  constructor
  · refine Fits.of_comap _ _ ?_
    refine (Fits.int (b := b) ?_).mono (by omega)
    rintro ⟨z,hz,hz'⟩
    change -(n:ℤ) ≤ z at hz
    change z ≤ n at hz'
    change z.natAbs < _
    omega
  let e : Fin (2*n+1) ≃ Set.Icc (-(n:ℤ)) (n:ℤ) :=
    { toFun := fun i ↦ ⟨(i.val : ℤ) - n, Set.mem_Icc.mpr (by omega)⟩
      invFun := fun z ↦ ⟨(z.val + n).toNat, by have := Set.mem_Icc.mp z.property; omega⟩
      left_inv := fun i ↦ Fin.ext (by dsimp; omega)
      right_inv := fun z ↦ Subtype.ext (by have := Set.mem_Icc.mp z.property; dsimp; omega) }
  have hb : 2*n+1 ≤ 2^(b+1) := by rw [pow_succ]; omega
  have run : Runs (128*(b+2)) e := by
    refine (Honors.of_comap Subtype.val Subtype.val_injective ?_).reads
    refine Honors.pre id (Wired.finVal.pair (Wired.const n))
      (Honors.int_of_nats (b := b+1) ?_ ?_)
    · exact fun i ↦ i.isLt.trans_le hb
    · exact fun _ ↦ show n < _ by omega
  exact ((Box.fin_le hb).easy.reindex_runs e run).mono (by omega)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
