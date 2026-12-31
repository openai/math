module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct.Mount

/-!
# Basic bare price rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct

open OC Filter

open scoped Ac Classical
open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed (Ports)
variable {s : Scale} {F : Type} [CommRing F]
variable {R : Ac.{0}} [Tensor R] {g : R → Prop}
variable {N L : Type} {T U : Tag N}
variable {A B A' B' C : Bundle s}
variable (e : Env s F N R g)

namespace Env

open Analysis.Langlands

section
variable (a : Mount A) (b : Mount B)

lemma link_sum {J : Type} [Finite J] (t : A.grade = B.grade)
    (u : J → Block F A B) (h : ∀ j, Allowed e.p A B (u j)) :
    e.link a b (fun n y x => ∑ᶠ j, u j n y x) = ∑ᶠ j, e.link a b (u j) := by
  let := Fintype.ofFinite J
  simp only [finsum_eq_sum_of_fintype]
  generalize (Finset.univ : Finset J) = v
  suffices Allowed e.p A B (fun n y x => ∑ j ∈ v, u j n y x) ∧
      e.link a b (fun n y x => ∑ j ∈ v, u j n y x) = ∑ j ∈ v, e.link a b (u j) from this.2
  induction v using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨.zero t, e.link_zero _ _ t⟩
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi, ← ih.2]
    exact ⟨(h i).add ih.1, e.link_add _ _ (h i) ih.1⟩

lemma link_support {f} (h : Allowed e.p A B f) (hn : e.link a b f ≠ 0)
    {P : Prop} (w : ∀ᶠ n in s.U, ∀ y x, f n y x ≠ 0 → P) : P := by
  by_contra k
  refine hn ((e.link_congr a b h ?_).trans (e.link_zero _ _ h.grade))

  exact w.mono fun _ hw y x => not_ne_iff.mp (mt (hw y x) k)

lemma link_select {J : Type} [Finite J] (t : A.grade = B.grade)
    (u : J → Block F A B) (h : ∀ j, Runs e.p A B (u j)) (P : J → Prop) [DecidablePred P] :
    e.link a b (fun n y x => ∑ᶠ j, if P j then u j n y x else 0) =
    ∑ᶠ j, if P j then e.link a b (u j) else 0 := by
  have w (j) := ((h j).ite (P j)).allowed
  rw [e.link_sum a b t _ w]
  congr 1
  funext j
  by_cases k : P j
  · simp [k]
  · simp only [ite_eq_right k]
    exact e.link_zero _ _ t

end

variable [Finite L]
variable {f : Entries F L A B T}

lemma congr (h : Valid e.p A B T f) {u}
    (w : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n y x = u l t n y x) :
    e.bare A B T f = e.bare A B T u :=
  congrArg (e.q.token _ _ T.fmt T.score) (funext fun l => funext fun t =>
    e.link_congr _ _ (h.runs l t).allowed (w l t))

lemma pull (h : Valid e.p A B T f) {M : Type} [Finite M] (u : M → L) :
    e.bare A B T (fun m => f (u m)) = Probe.pull u (e.bare A B T f) :=
  (e.q.pull_token (e.legal _ _ h) u).symm


lemma push (h : Valid e.p A B T f) {M : Type} [Finite M] (u : L → M) :
    e.bare A B T (fun m t n y x => ∑ᶠ l, if u l = m then f l t n y x else 0) =
      Probe.push u (e.bare A B T f) := by
  unfold bare token
  rw [e.q.push_token (e.legal _ _ h)]
  refine congrArg _ (funext fun m => funext fun t => ?_)
  rw [gather_finsum]
  exact e.link_select _ _ h.grade _ (fun l => h.runs l t) (fun l => u l = m)

lemma zero (T) (t : A.grade = B.grade) :
    e.bare A B T (fun (_ : L) _ _ _ _ => 0) = ⊥ := by
  refine Eq.trans (congrArg (e.q.token _ _ _ _) ?_) (e.q.token_zero ..)
  exact funext fun _ => funext fun _ => e.link_zero _ _ t

lemma tensor (h : Valid e.p A B T f) {u} (k : Valid e.p A' B' U u) :
    e.bare (A ⊗ᵦ A') (B ⊗ᵦ B') (T ⊗ₜₛ U)
      (fun l t n y x => f l t.1 n y.1 x.1 * u l t.2 n y.2 x.2) =
    e.bare A B T f * e.bare A' B' U u := by
  rw [e.mounted (.pair (.any _) (.any _)) (.pair (.any _) (.any _)) (h.tensor k)]
  refine Eq.trans (congrArg (e.q.token _ _ _ _) ?_)
    (e.q.token_tensor (e.legal _ _ h) (e.legal _ _ k))
  exact funext fun l => funext fun t =>
    e.link_tensor _ _ _ _ (h.runs l t.1).allowed (k.runs l t.2).allowed


lemma seq (h : Valid e.p A B T f) {u} (k : Valid e.p B C U u)
    {z : Entries F L A C (T ⊗ₜₛ U)}
    (w : ∀ l t n c a, z l t n c a = ∑ᶠ b, u l t.2 n c b * f l t.1 n b a) :
    Valid e.p A C (T ⊗ₜₛ U) z ∧
    e.bare A C (T ⊗ₜₛ U) z ≤ e.bare A B T f * e.bare B C U u := by
  rw [funext fun l => funext fun t => funext fun n => funext fun c => funext (w l t n c)]
  refine ⟨⟨h.grade.trans k.grade, fun l t => (h.runs l t.1).seq (k.runs l t.2)⟩, ?_⟩
  refine Eq.trans_le (congrArg (e.q.token _ _ _ _) ?_)
    (e.q.token_seq (e.legal _ _ h) (e.legal _ _ k))
  exact funext fun l => funext fun t =>
    e.link_seq _ _ _ (h.runs l t.1).allowed (k.runs l t.2).allowed

lemma reindex (h : Valid e.p A B T f) (d : T.Val ≃ U.Val)
    (fmt : ∀ x t t', U.fmt.eqAt x (d t) (d t') ↔ T.fmt.eqAt x t t')
    (fee : ∀ t, U.score (d t) = T.score t) {z}
    (w : ∀ l t n y x, z l (d t) n y x = f l t n y x) :
    e.bare A B U z = e.bare A B T f :=
  e.q.token_reindex (e.legal _ _ h) d fmt fee fun l t => by congr; funext n y x; apply w


lemma erase (h : Valid e.p A B T f) (r : T.Val → Option U.Val) (S : T.Val → Prop)
    (d : Directed.Erasure T.fmt U.fmt S r)
    (live : ∀ l t, ∀ᶠ n in s.U, ∀ y x, f l t n y x ≠ 0 → S t)
    (c : ℝ)
    (fee : ∀ l t u, r t = some u →
      ∀ᶠ n in s.U, ∀ y x, f l t n y x ≠ 0 → U.score u ≤ T.score t + c)
    {z} (w : ∀ l u n y x, z l u n y x = ∑ᶠ t, if r t = some u then f l t n y x else 0) :
    e.bare A B U z ≤ (e.bare A B T f).shift c := by
  have shrink t : (∃ l, e.link (.any _) (.any _) (f l t) ≠ 0) → S t :=
    fun ⟨l,h'⟩ => e.link_support _ _ (h.runs l t).allowed h' (live l t)
  refine Eq.trans_le (congrArg (e.q.token _ _ _ _) ?_)
    (e.q.token_erase_cost (e.legal _ _ h) r ⟨?_,?_⟩ U.ok c
      (fun l t h' u ht => e.link_support _ _ (h.runs l t).allowed h' (fee l t u ht)))
  · funext l u
    rw [funext fun n => funext fun y => funext (w l u n y)]
    exact e.link_select _ _ h.grade _ (h.runs l) (fun t => r t = some u)
  · exact fun i hi a => (d.drop i (shrink i hi) a).imp fun _ b j hj => b j (shrink j hj)
  · exact fun i j hi hj => d.localize i j (shrink i hi) (shrink j hj)


abbrev empty (A : Bundle s) [IsEmpty A.Slot] : Mount A :=
  let d := Iso.empty A
  ⟨.one,d.symm.route,d.route,rfl,fun n _ => (d.row n).symm_apply_apply _,
    fun n _ => (d.row n).apply_symm_apply _⟩

lemma price {f : Entries F Unit A B T} (h : Valid e.p A B T f)
    (a : Mount A) (b : Mount B) :
    (e.bare A B T f).price =
      wExtend (e.q.val (e.mp a) (e.mp b) T.fmt T.score (fun t => e.link a b (f () t))) := by
  rw [e.mounted a b h, token, e.q.price_token (e.legal a b h)]
  simp [finsum_unique]

open Tensor (Format)

lemma on_single {x : Book N} (h : T.fmt.On {x}) : T.fmt = .single x := by
  refine Format.ext (fun y i j => ?_)
  rw [Format.single_eqAt]
  by_cases k : y = x
  · subst y
    exact ⟨fun u _ => T.fmt.sep fun z => if g : z = x then g ▸ u else h (by simpa) _ _,
      fun p => p rfl ▸ (T.fmt.equiv x).refl j⟩
  · exact ⟨fun _ e => (k e).elim, fun _ => h (by simpa) i j⟩


lemma instant {x : Book N} (a : A.On {x}) (b : B.On {x}) (k : T.fmt.On {x})
    {f : Entries F Unit A B T} (h : Valid e.p A B T f) (c : ℝ)
    (w : ∀ d > c, ∀ t, ∀ᶠ n in s.U, ∀ y x, e.p.le n (f () t n y x) (d - T.score t)) :
    (e.bare A B T f).price ≤ c := by
  obtain ⟨z,t⟩ := x
  have u (p : Mount A) : (e.mp p).At t 0 := e.here fun i =>
    (p.j.time i).symm.trans (congrArg Prod.snd (Finset.mem_singleton.mp (a _)))
  have v (q : Mount B) : (e.mp q).At t 0 := e.here fun i =>
    (q.j.time i).symm.trans (congrArg Prod.snd (Finset.mem_singleton.mp (b _)))
  have bd (p : Mount A) (q : Mount B) :
      e.q.val (e.mp p) (e.mp q) (.single (0,t)) T.score (fun i => e.link p q (f () i)) ≤ c := by
    rw [e.q.law.instant _ _ (e.good _) (e.good _) (u p) (v q)]
    refine ciSup_le' (fun i => ?_)
    have m := e.matrix ((h.runs () i).allowed.pull p.i q.i)
    refine (add_le_add_left (e.compat.size _ _ _ m (c - T.score i) ?_) _).trans ?_
    · intro d hd
      filter_upwards [w (d + T.score i) (sub_lt_iff_lt_add.mp hd) i] with n hn y x
      rw [add_sub_cancel_right] at hn
      exact hn _ _
    · rw [← WithBot.coe_add, sub_add_cancel]
  by_cases hz : z = 0
  · subst z
    rw [e.price h (.any _) (.any _), ← wExtend_coe, wExtend_le, on_single k]
    exact bd ..
  · have : IsEmpty A.Slot := ⟨fun i => hz
      (congrArg Prod.fst (Finset.mem_singleton.mp (a i)).symm)⟩
    have : IsEmpty B.Slot := ⟨fun i => hz
      (congrArg Prod.fst (Finset.mem_singleton.mp (b i)).symm)⟩
    rw [e.price h (empty A) (empty B), ← wExtend_coe, wExtend_le, on_single k]
    exact ((e.q.law.single _ _ _).trans (e.q.law.single _ _ _).symm).trans_le
      (bd (empty A) (empty B))

end Env
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Construct
