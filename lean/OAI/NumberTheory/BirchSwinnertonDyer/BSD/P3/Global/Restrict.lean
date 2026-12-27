module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Series.Point
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.Balance


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A family of cells, with total volume ≤ 1. -/
structure Tiling (d : Type) [Fintype d] where
  n : ℕ
  q : Fin n → RCell d
  apart : Pairwise (fun i k => (q i).Apart (q k))
  bound : ∑ i, (q i).vol ≤ 1

namespace Tiling

variable {d : Type} [Fintype d]

abbrev ι (P : Tiling d) := Fin P.n

instance : Countable (RCell d) := by
  have ex (q : RCell d) : ∃ s : (d → ℚ) × ℚ,
      q.lo = (fun i => (s.1 i : ℝ)) ∧ q.side = s.2 := by
    choose f hf using q.lo_rat
    obtain ⟨m,n,_,_,e⟩ := q.rat
    exact ⟨⟨f,m/n⟩, funext hf, by simp [e]⟩
  choose code h using ex
  refine Function.Injective.countable (f := code) ?_
  intro p q e
  have k := h p
  rw [e] at k
  have l := k.1.trans (h q).1.symm
  have s := k.2.trans (h q).2.symm
  rcases p with ⟨⟨⟩⟩
  rcases q with ⟨⟨⟩⟩
  cases l; cases s; rfl

instance : Countable (Tiling d) := by
  let f (P : Tiling d) : Σ n, Fin n → RCell d := ⟨_, P.q⟩
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨⟩ ⟨⟩ h
  cases h; rfl

def vol (P : Tiling d) := ∑ i, (P.q i).vol

lemma nonneg (P : Tiling d) : 0 ≤ P.vol :=
  Finset.sum_nonneg (fun _ _ => (Cell.vol_pos _).le)

lemma le (P : Tiling d) : P.vol ≤ 1 := P.bound

def whole (d : Type) [Fintype d] : Tiling d where
  n := 1
  q _ := {
    lo := fun _ => 0
    side := 1
    lo_rat _ := ⟨0,by simp⟩
    lo_nonneg := fun _ => le_rfl
    end_le := by simp
    side_pos := zero_lt_one
    side_le := le_rfl
    rat := ⟨1,1,by decide,by decide,by simp⟩ }
  apart := fun {_ _} e => False.elim (e (Subsingleton.elim ..))
  bound := by simp [Cell.vol]

lemma whole_vol : (whole d).vol = 1 := by simp [vol, whole, Cell.vol]

end Tiling

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y : C} {A : Act σ X} {B : Act σ Y} {t : Stats C}

namespace RTests

variable (T : RTests σ)

/-- RTest on a tiling. -/
def patch (l : T.L) (P : Tiling T.d) (A : Act σ X) : Subobject (arr X (T.out l)) :=
  Finset.univ.sup (fun i => T.image l (P.q i) A)

lemma image_le_patch (l) (P : Tiling T.d) (A : Act σ X) (i) :
    T.image l (P.q i) A ≤ T.patch l P A :=
  Finset.le_sup (f := fun i => T.image l (P.q i) A) (Finset.mem_univ i)

lemma patch_array (l P) (A : Act σ X) (a : Tray C) :
    T.patch l P (A.array a) = ((a.rows X).cols _).cut (T.patch l P A) := by
  simp only [patch, image_array, Rows.cut_finset_sup]

variable {T} {l : T.L} {m : Mass C}

lemma patch_inv (hx : A.Valid (T.b l).s) (P) :
    (A.pow _).Inv ∅ (T.patch l P A) :=
  Finset.sup_induction .bot (fun _ h _ k => h.sup k) (fun _ _ => image_inv hx _)

lemma patch_push {f : X ⟶ Y} (h : A.Eqv B (T.b l).s f) [Epi f] (P) :
    (T.patch l P A).push (amap _ f) = T.patch l P B := by
  simp only [patch, Subobject.push_finset_sup, image_push h]

open Subobject

lemma sep_size (ind : T.Independent C) (hx : A.Valid (T.b l).s) (hf : m.Finite X)
    (P : Tiling T.d) (U : P.ι → Subobject (arr X (T.out l)))
    (h : ∀ i, U i ≤ T.image l (P.q i) A) (s : Finset P.ι) :
    m.size (s.sup U) = ∑ i ∈ s, m.size (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have d : U i ⊓ s.sup U = ⊥ := by
      apply le_bot_iff.mp
      refine (inf_le_inf (h i) (Finset.sup_mono_fun (fun j _ => h j))).trans ?_
      exact (ind l hx.obj P.q P.apart i s hi).le
    rw [Finset.sum_insert hi, ← ih, Finset.sup_insert,
      ← (hf.rows (std ..)).size_modular, d, Mass.size_bot, zero_add]

lemma patch_size (ind : T.Independent C) (hx : A.Valid (T.b l).s) (hf : m.Finite X) (P) :
    m.size (T.patch l P A) = ∑ i, m.size (T.image l (P.q i) A) :=
  sep_size ind hx hf P _ (fun _ => le_rfl) _

lemma meet_band (hx : A.Valid (T.b l).s) {U} (hu : A.Inv (T.b l).s U) (q) :
    m.size ((std X _).cut U ⊓ T.band l q A) = T.read m l q A U := by
  let V := (std X _).cut (ι := T.tgt l q) U
  let p := T.proj l q A
  apply congrArg m.size
  change V ⊓ imageSubobject p = V.push p
  apply le_antisymm
  · have h := push_mono p (push_pull_le p V)
    rw [← push_comp, proj_idem hx q, push_pull] at h
    rwa [inf_comm]
  · exact le_inf (hu.eval _).push_le (push_le_image ..)

/-- Subtract full-patch measurements after projecting. -/
lemma meet_patch (ind : T.Independent C) (hf : m.Finite X)
    (hx : A.Valid (T.b l).s) {U} (hu : A.Inv (T.b l).s U) (loss : ℝ)
    (bal : ∀ q, T.read m l q A U = m.size U * T.rate l q)
    (charge : ∀ q, m.size (T.image l q A) - m.size (T.image l q (A.quot U)) =
      m.size (T.band l q A) - m.size (T.band l q (A.quot U)) - q.vol * loss)
    (P : Tiling T.d) :
    m.size ((std X _).cut U ⊓ T.patch l P A) = P.vol * (T.β l * m.size U - loss) := by
  have e {ι : Type} [Fintype ι] (V : Subobject (arr X ι)) :
      m.size ((std X _).cut U ⊓ V) = m.size V - m.size (V.push (amap _ U.proj)) := by
    rw [inf_comm, ← kernel_amap_proj, eq_sub_iff_add_eq]
    exact (hf.rows (std ..)).size_inf_push ..
  rw [e, patch_push hu.proj, patch_size ind hx hf, patch_size ind (hx.quot hu) (hf.quot U),
    ← Finset.sum_sub_distrib, Tiling.vol, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [charge, ← band_push hu.proj, ← e, meet_band hx hu, bal, rate]
  ring

abbrev N (T : RTests σ) (l : T.L) := Fintype.card (T.out l)

end RTests

universe d v

/-- Data in the packing contradiction. -/
structure Clash (σ : Supports I R) (t : Stats C) where
  W : RObj R C
  S : Series σ
  [bond : S.Bond C]
  T : RTests σ
  U : Subobject W.X
  j : ℤ
  c : ℝ
  ex : S.Exact t.r (Act.full σ W)
  one : t.r W.X = 1
  distinguished : S.Distinguished t (Act.full σ W) U j c
  h : Height t W.X
  recovers : RecoverySlot W.X
  good : T.Good.{d,v} S W t.rank t.e.ext recovers j
  c₀ : ℝ
  c₀_pos : 0 < c₀
  K : ℝ
  price : ℝ
  price_pos : 0 < price
  cost (B : ℕ) (X Y : Subobject W.X) :
    U ≤ Y → recovers B X Y →
    B * c₀ ≤ B * ((t.r W.X - t.r.size X) * price + t.e (U.grade Y)) + K + h.one X

namespace Clash

attribute [instance] bond

variable (D : Clash.{d,v} σ t)

abbrev src := Act.full σ D.W

abbrev tgt := D.src.quot D.U

lemma eqv : D.src.Eqv D.tgt ∅ D.U.proj := D.distinguished.inv.proj

lemma fin : t.e.Finite D.U.quot := t.small D.distinguished.zero

lemma width (a : Tray C) : t.r (a.obj D.W.X) = a.n := by
  rw [Mass.tray, D.one, mul_one]

lemma ac : AC t.r t.e D.src D.tgt D.U.proj where
  eqv := D.eqv
  epi := inferInstance
  fin := D.fin
  bd ε he := by
    obtain ⟨K,hk,bd⟩ := D.distinguished.ac ε he
    refine ⟨K,hk,fun a _ hu => ?_⟩
    rw [D.width, mul_comm ε]
    exact bd a hu

lemma law (q) : D.T.PairLaw t.r q D.src := D.good.law D.one _

variable {l : D.T.L} [Uncountable I]

lemma image_rank (ex : D.S.Exact t.r A) (hx : A.Valid (D.T.b l).s) (q) :
    t.r.size (D.T.image l q A) = t.r.size (D.T.band l q A) := by
  have e : t.r.size (D.T.image l q A) + q.vol * D.S.f t.r A D.j =
      t.r.size (D.T.band l q A) := by
    rw [Series.f_H _ hx]
    exact (D.good.computes l).rank q hx.obj
  simpa only [ex.f_zero, mul_zero, add_zero] using e

lemma image_entropy (hx : A.Valid (D.T.b l).s) (hz : t.r X = 0) (q) :
    t.e.size (D.T.image l q A) + q.vol * D.S.f t.e A D.j =
      t.e.size (D.T.band l q A) := by
  rw [Series.f_real, Series.fExt_H _ _ hx, Mass.size_eq, Mass.size_eq]
  exact (D.good.computes l).entropy q hx.obj hz

lemma src_rate (l q) : t.r.size (D.T.image l q D.src) = q.vol * D.T.β l :=
  (D.image_rank D.ex (Act.valid_full ..) q).trans (D.good.band ..)

lemma beta_le (l) : D.T.β l ≤ D.T.N l := by
  let q := (Tiling.whole D.T.d).q (0 : Fin 1)
  have vol : q.vol = 1 := by simp [q, Tiling.whole, Cell.vol]
  have e := t.size_le (D.T.image l q D.src)
  rwa [D.src_rate, vol, one_mul, t.r.rows (std ..), D.one, mul_one] at e

/-- Source restriction. -/
lemma restrict_src {a : Tray C} {U} (hu : (D.src.array a).Inv ∅ U) :
    ∀ᶠ l in D.T.labels, ∀ P,
      t.r.size ((std _ _).cut U ⊓ D.T.patch l P (D.src.array a)) = P.vol * D.T.β l * t.r.size U := by
  have bal := eventually_countable_forall.mpr (fun q =>
    ((D.law q).array a).balance (AC.self (t.fin _) _) hu)
  filter_upwards [D.T.tendsto.eventually hu.often, bal] with l h b P
  have v := (Act.valid_full σ D.W (D.T.b l).s).array a
  rw [RTests.meet_patch D.good.independent (t.fin _) v h 0 b _ P, sub_zero, mul_assoc]
  intro q
  rw [D.image_rank (D.ex.array a) v, D.image_rank ((D.ex.array a).quot hu) (v.quot h)]
  simp

/-- Target restriction. -/
lemma restrict_tgt {a : Tray C} {U} (hu : (D.tgt.array a).Inv ∅ U) :
    ∀ᶠ l in D.T.labels, ∀ P,
      t.e.size ((std _ _).cut U ⊓ D.T.patch l P (D.tgt.array a)) ≤
        P.vol * (D.T.β l - D.c) * t.e.size U := by
  have bal := eventually_countable_forall.mpr (fun q =>
    ((D.law q).array a).balance (D.ac.array a) hu)
  filter_upwards [D.T.tendsto.eventually hu.often, bal,
    D.T.tendsto.eventually ((D.eqv.valid_tgt D.ex.valid).array a).often] with l h b v P
  have z : t.r (a.obj D.U.quot) = 0 := by rw [Mass.tray, D.distinguished.zero, mul_zero]
  have y : t.r U.quot = 0 :=
    le_antisymm (((t.fin _).le_epi U.proj).trans_eq z) (t.r.nonneg _)
  let loss := D.S.f t.e (D.tgt.array a) D.j - D.S.f t.e ((D.tgt.array a).quot U) D.j
  have pen : D.c * t.e.size U ≤ loss := le_sub_iff_add_le'.mpr (D.distinguished.penalty a hu)
  rw [RTests.meet_patch D.good.independent (D.fin.tray _) v h loss b]
  · rw [mul_assoc, sub_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left pen _) P.nonneg
  · intro q
    rw [← D.image_entropy v z, ← D.image_entropy (v.quot h) y]
    dsimp only [loss]
    ring

lemma lower : ∀ᶠ l in D.T.labels, D.c ≤ D.T.β l := by
  filter_upwards [D.restrict_tgt (a := .unit C) .top] with l hl
  specialize hl (.whole _)
  rw [Tiling.whole_vol, one_mul, Mass.size_top] at hl
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ((t.e.size_nonneg _).trans hl) D.distinguished.mass)

end Clash

namespace RTests.Source

variable {T : RTests σ} {W : RObj R C} {r : Len C ℝ} {w ε : ℝ}
variable (s : T.Source W r w ε)

/-- Thin source patch. -/
def thin (l : T.L) (P : Tiling T.d) : Subobject (arr W.X (T.out l)) :=
  Finset.univ.sup fun i => s.minus l (P.q i)

lemma thin_le (l) (P : Tiling T.d) (hw : ∀ i, (P.q i).side = w) :
    s.thin l P ≤ T.patch l P (Act.full σ W) :=
  Finset.sup_mono_fun (fun i _ => s.le _ _ (hw i))

end RTests.Source

lemma Clash.thin_loss (D : Clash σ t) {w ε : ℝ} (s : D.T.Source D.W t.rank w ε)
    (he : 0 ≤ ε) (l) (P : Tiling D.T.d) (hw : ∀ i, (P.q i).side = w) :
    t.r.size (D.T.patch l P D.src) - t.r.size (s.thin l P) ≤ ε := by
  rw [RTests.Source.thin, RTests.sep_size (l := l) D.good.independent
    (Act.valid_full σ D.W _) (t.fin _) P _
    (fun i => s.le _ _ (hw i)), RTests.patch_size D.good.independent
      (Act.valid_full σ D.W _) (t.fin _), ← Finset.sum_sub_distrib]
  refine le_trans ?_ (mul_le_of_le_one_left he P.le)
  rw [Tiling.vol, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => sub_le_iff_le_add'.mpr (s.bound _ _ (hw i)))

end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
