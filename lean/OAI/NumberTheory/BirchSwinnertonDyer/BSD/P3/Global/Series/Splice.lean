module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.CohomExact


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P3.Global

open SharedCat Filter
attribute [local instance] Abelian.hasFiniteBiproducts

variable {I : Type} {R : Type*} [Ring R] {σ : Supports I R}
variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {A : Act σ X}

namespace Series

variable (S : Series σ) (A : Act σ X) (b : Block I) (j : ℤ)

/-- The boundary operation. -/
def branchBd (U : Subobject X) : Subobject (S.term b X j) :=
  ((S.row b X (j-1)).cut U).push (S.d b A (j-1) j)

/-- The cut for a sliced event. -/
def splice (U V : Subobject X) : Subobject (S.term b X j) :=
  (S.row b X j).cut U ⊔ S.branchBd A b j V

private lemma B_mono : Monotone (S.branchBd A b j) :=
  fun _ _ e => Subobject.push_mono _ ((S.row ..).cut_mono e)

private lemma B_top : S.branchBd A b j ⊤ = S.bd b A j := by
  rw [branchBd, Rows.cut_top, Subobject.push_top]; rfl

lemma splice_sup (U V U' V') :
    S.splice A b j (U ⊔ U') (V ⊔ V') = S.splice A b j U V ⊔ S.splice A b j U' V' := by
  unfold splice branchBd
  rw [Rows.cut_sup, Rows.cut_sup, Subobject.push_sup, sup_sup_sup_comm]

lemma splice_bit : S.splice A b j ⊥ ⊤ = S.bd b A j := by
  rw [splice, B_top, Rows.cut_bot, bot_sup_eq]

variable {A b} {U V : Subobject X}

private lemma B_le (u : A.Inv b.s U) : S.branchBd A b j U ≤ (S.row b X j).cut U :=
  u.eval _

lemma splice_self (u : A.Inv b.s U) : S.splice A b j U U = (S.row b X j).cut U :=
  sup_eq_left.mpr (S.B_le j u)

lemma splice_inv {s} (h : A.Valid (b.s ∪ s)) (d : Disjoint b.s s)
    (u : A.Inv s U) (v : A.Inv s V) :
    (S.step b A j).Inv s (S.splice A b j U V) :=
  (u.cut _).sup ((v.cut _).push (S.eqv_d h d _ _))

variable [Uncountable I] {S} [S.Bond C] {m : Mass C}

private lemma slice_bd (h : A.Valid b.s) (u : A.Inv b.s U) (g : S.Good m A U) :
    S.Good m (S.step b A j) (S.branchBd A b j U) ∧
    m.size (S.branchBd A b j U) = S.frac b j * (S.n b j * m.size U) := by
  rw [show S.branchBd A b j U = (S.bd b (A.sub U) j).push (amap _ U.arrow)
    from (u.push_image_arrow _).symm, m.size_push_mono]
  exact ⟨(g.ac.probe_good (h.sub u) j .bd).push (u.empty.arrow.pow _),
    g.ac.size_frac (h.sub u) j .bd⟩

private lemma slice_cyc (h : A.Valid b.s) (u : A.Inv b.s U) (g : S.Good m A U) :
    S.Good m (S.step b A j) ((S.row b X j).cut U ⊓ S.cyc b A j) ∧
    m.size ((S.row b X j).cut U ⊓ S.cyc b A j) = S.frac b j * (S.n b j * m.size U) := by
  rw [← S.push_cyc u, m.size_push_mono]
  exact ⟨(g.ac.probe_good (h.sub u) j .cyc).push (u.empty.arrow.pow _),
    g.ac.size_frac (h.sub u) j .cyc⟩

lemma splice_rule (p : S.Exact m A) (h : A.Valid b.s)
    (u : A.Inv b.s U) (v : A.Inv b.s V) (e : U ≤ V)
    (g : S.Good m A U) (k : S.Good m A V) :
    S.Good m (S.step b A j) (S.splice A b j U V) ∧
    m.size (S.splice A b j U V) =
      S.n b j * ((1-S.frac b j) * m.size U + S.frac b j * m.size V) := by
  let T := (S.row b X j).cut U
  obtain ⟨-,r⟩ := slice_bd j h u g
  obtain ⟨g₂,t⟩ := slice_bd j h v k
  obtain ⟨gc,r'⟩ := slice_cyc j h u g
  have lo : S.branchBd A b j U ≤ T ⊓ S.branchBd A b j V := le_inf (S.B_le j u) (S.B_mono A b j e)
  have hi : T ⊓ S.branchBd A b j V ≤ T ⊓ S.cyc b A j := by
    apply inf_le_inf_left
    exact (S.B_mono A b j le_top).trans ((S.B_top ..).le.trans (S.bd_le h j))
  have ex := p.step b j
  have eq := le_antisymm (ex.fin.size_mono hi)
    ((r'.trans r.symm).le.trans (ex.fin.size_mono lo))
  have g₁ : S.Good m (S.step b A j) T := g.rows ex.valid (A.align_pow ..)
  refine ⟨(g₁.inf_iff g₂).mp (gc.smaller (g₁.inv.inf g₂.inv) hi eq), ?_⟩
  have w := ex.fin.size_modular T (S.branchBd A b j V)
  rw [eq, r', t, m.size_cut, ← n] at w
  change m.size (T ⊔ _) = _
  linarith

end Series
end BSD.P3.Global

end OAI.NumberTheory.BirchSwinnertonDyer
