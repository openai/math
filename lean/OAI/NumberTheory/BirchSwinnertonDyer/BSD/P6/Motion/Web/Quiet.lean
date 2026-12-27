module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web.Cuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.ProductRank
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Tactic.Tactic

/-!
# Edge precision

Zero test, in an all-allowances formulation.
Weight charge is on **reduced space** after both cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web
open _root_.CategoryTheory CategoryTheory P3.Vol Ban _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
open scoped ENNReal

variable {P : Probe.{0}} [P.Saturated]
variable {I K D : Type} (G : Web P D) {X Y Z : I × D → Ban ℝ P}

def Pass (u : I → ℝ) (R : Rate I) (s : I → ℝ) (f : G.EOp X Y) : Prop :=
  ∃ (S : Cuts X) (T : Cuts Y), G.levels.Cheap u R (G.trim S T f) ∧
    ∃ B : Growth, ∀ x : I × ℕ × D, B |u x.1| ≤ x.2.1 →
      Width (S x) (rankFee (s x.1)) ∧ (T x).rank ≤ rankFee (s x.1)

def Quiet (u : I → ℝ) (R : Rate I) (f : G.EOp X Y) : Prop :=
  ∀ ⦃K : Type⦄ (r : K → I) {v : K → ℝ}, Poly v (u ∘ r) →
    ∀ s, Poly v s → G.Pass v (R.pull r) s (G.pull r f)

variable {G} {u w z s t : I → ℝ} {R R' : Rate I} {f g : G.EOp X Y}

namespace Cheap

lemma pass (h : G.Cheap u R f) : G.Pass u R s f :=
  ⟨fun _ => ⊤, fun _ => ⊥, h.trim, 0, fun _ _ => ⟨.top, by simp⟩⟩

lemma quiet (h : G.Cheap u R f) : G.Quiet u R f :=
  fun _ _ _ hr _ _ => (h.pull _ hr).pass

end Cheap

lemma fee_add (s : ℝ) : rankFee (s+1) + rankFee (s+1) ≤ rankFee s := by
  simpa only [one_mul] using ScaledWeight.add_allowance (h := s) (s := 1) le_rfl

namespace Pass

lemma add (h : G.Pass u R (fun i => s i+1) f) (k : G.Pass u R (fun i => s i+1) g) :
    G.Pass u R s (f+g) := by
  obtain ⟨S,T,ha,A,h⟩ := h
  obtain ⟨S',T',hb,B,k⟩ := k
  refine ⟨S ⊓ S',T ⊔ T',?_,A+B,fun x le => ?_⟩
  · rw [show G.trim _ _ (f+g) = G.trim _ _ f + G.trim _ _ g from funext fun _ => by simp [trim]]
    exact (trim_mono ha inf_le_left le_sup_left).add (trim_mono hb inf_le_right le_sup_right)
  · rw [Growth.add_apply] at le
    specialize h x ((le_add_of_nonneg_right (by positivity)).trans le)
    specialize k x ((le_add_of_nonneg_left (by positivity)).trans le)
    exact ⟨(h.1.inf k.1).mono (fee_add _),
      (Space.rank_sup_le ..).trans ((add_le_add h.2 k.2).trans (fee_add _))⟩

lemma neg (h : G.Pass u R s f) : G.Pass u R s (-f) := by
  obtain ⟨S,T,ha,h⟩ := h
  refine ⟨S,T,?_,h⟩
  rw [show G.trim S T (-f) = -G.trim S T f from funext fun _ => by simp [trim]]
  exact ha.neg

lemma pre (h : G.Pass u R s f) {a : VH Z X} (ha : vwt u 0 a) :
    G.Pass u R s (G.pre a f) := by
  obtain ⟨S,T,hb,B,h⟩ := h
  refine ⟨fun x => (S x).pull (a _), T, trim_pre hb ha (fun _ => Space.push_pull_le ..),
    B,fun x le => ⟨(h x le).1.pull _, (h x le).2⟩⟩

lemma post (h : G.Pass u R s f) {a : VH Y Z} (ha : vwt u 0 a) :
    G.Pass u R s (G.post f a) := by
  obtain ⟨S,T,hb,B,h⟩ := h
  exact ⟨S,fun x => (T x).push (a _), trim_post hb ha (fun _ => le_rfl),
    B,fun x le => ⟨(h x le).1, ((T x).rank_push_le _).trans (h x le).2⟩⟩

end Pass


lemma pull_pre (a : VH Z X) (f : G.EOp X Y) (r : K → I) :
    G.pull r (G.pre a f) = G.pre (fun x => a (rerow r x)) (G.pull r f) :=
  rfl

lemma pull_post (f : G.EOp X Y) (a : VH Y Z) (r : K → I) :
    G.pull r (G.post f a) = G.post (G.pull r f) (fun x => a (rerow r x)) :=
  rfl

namespace Quiet

lemma zero : G.Quiet u R (0 : G.EOp X Y) := Cheap.zero.quiet

lemma pass (h : G.Quiet u R f) (hs : Poly u s) : G.Pass u R s f :=
  h id (Poly.refl _) s hs

lemma pull (h : G.Quiet u R f) (r : K → I) {v} (hr : Poly v (u ∘ r)) :
    G.Quiet v (R.pull r) (G.pull r f) :=
  fun _ k _ hk => h (r ∘ k) (hk.trans (hr.comp k))

lemma mono (h : G.Quiet u R f)
    (hh : R.strict = false → R'.strict = false ∧ R.w ≤ R'.w) :
    G.Quiet u R' f := by
  intro K r v hr s hs
  obtain ⟨S,T,ha,h⟩ := h r hr s hs
  exact ⟨S,T,ha.mono (fun h => ⟨(hh h).1,fun _ => (hh h).2 _⟩),h⟩

lemma add (h : G.Quiet u R f) (k : G.Quiet u R g) : G.Quiet u R (f+g) := by
  intro K r v hr s hs
  exact (h r hr (fun i => s i+1) (by growth_bound)).add (k r hr _ (by growth_bound))

lemma neg (h : G.Quiet u R f) : G.Quiet u R (-f) :=
  fun _ r _ hr s hs => (h r hr s hs).neg

lemma sub (h : G.Quiet u R f) (k : G.Quiet u R g) : G.Quiet u R (f-g) :=
  sub_eq_add_neg f g ▸ h.add k.neg

lemma pre (h : G.Quiet u R f) {a : VH Z X} (ha : vwt u 0 a) :
    G.Quiet u R (G.pre a f) := by
  intro K r v hr s hs
  rw [pull_pre]
  exact (h r hr s hs).pre (ha.pull r hr)

lemma post (h : G.Quiet u R f) {a : VH Y Z} (ha : vwt u 0 a) :
    G.Quiet u R (G.post f a) := by
  intro K r v hr s hs
  rw [pull_post]
  exact (h r hr s hs).post (ha.pull r hr)

end Quiet


lemma fee_batch {ι : Type} [Fintype ι] (s : ℝ) :
    (∑ _ : ι, rankFee (s + ell (Fintype.card ι))) ≤ rankFee s := by
  rw [show rankFee s = ENNReal.ofReal (Real.exp (-(scale 0 * s))) by simp [rankFee]]
  apply ScaledWeight.sum_allowance
  simp [rankFee]

private lemma rank_batch {ι : Type} [Fintype ι] {A : Ban ℝ P}
    (T : ι → A.Space) (r : ℝ)
    (h : ∀ j, (T j).rank ≤ rankFee (r + ell (Fintype.card ι))) :
    (Finset.univ.sup T).rank ≤ rankFee r :=
  (Space.rank_finset_sup_le T Finset.univ).trans
    ((Finset.sum_le_sum fun j _ => h j).trans (fee_batch r))

section
variable (β : I → Type) [∀ i, Fintype (β i)] (hβ : Moderate u (fun i => Fintype.card (β i)))
variable {a : G.EOp (X ∘ rerow (Sigma.fst (β := β))) (Y ∘ rerow Sigma.fst)}
include hβ

lemma Pass.batch
    (h : G.Pass (u ∘ Sigma.fst) (R.pull Sigma.fst)
      (fun i => s i.1 + ell (Fintype.card (β i.1))) a) :
    G.Pass u R s (G.batch β a) := by
  obtain ⟨S,T,ha,B,h⟩ := h
  let S' : Cuts X := fun x => Finset.univ.inf fun j => S (⟨x.1,j⟩,x.2)
  let T' : Cuts Y := fun x => Finset.univ.sup fun j => T (⟨x.1,j⟩,x.2)
  refine ⟨S',T',?_,B,fun x le => ⟨?_,?_⟩⟩
  · rw [show G.trim S' T' (G.batch β a) =
      G.levels.batch (X := fun x => (S' x).obj) (Y := fun x => (T' x).quot) β
        (G.trim (X := X ∘ rerow Sigma.fst) (Y := Y ∘ rerow Sigma.fst)
          (fun q => S' (q.1.1,q.2)) (fun q => T' (q.1.1,q.2)) a)
      from funext fun _ => by simp [trim,Web.batch,Preadditive.comp_sum,Preadditive.sum_comp]]
    apply Cheap.batch _ hβ
    apply trim_mono ha
    · intro q
      exact Finset.inf_le (α := (X (q.1.1,q.2.2)).Space)
        (f := fun j => S (⟨q.1.1,j⟩,q.2)) (Finset.mem_univ q.1.2)
    · intro q
      exact Finset.le_sup (α := (Y (q.1.1,q.2.2)).Space)
        (f := fun j => T (⟨q.1.1,j⟩,q.2)) (Finset.mem_univ q.1.2)
  · exact (Width.finf _ _ _ (fun j => (h (⟨x.1,j⟩,x.2) le).1)).mono (fee_batch _)
  · exact rank_batch (A := Y (x.1,x.2.2)) (fun j => T (⟨x.1,j⟩,x.2)) (s x.1)
      (fun j => (h (⟨x.1,j⟩,x.2) le).2)

lemma Quiet.batch (h : G.Quiet (u ∘ Sigma.fst) (R.pull Sigma.fst) a) :
    G.Quiet u R (G.batch β a) := by
  intro L r v hr s hs
  let r' : Sigma (fun j => β (r j)) → Sigma β := fun j => ⟨r j.1,j.2⟩
  have ht := hr.trans (hβ.comp r)
  rw [show G.pull r (G.batch β a) = G.batch (X := X ∘ rerow r) (Y := Y ∘ rerow r)
    (fun j => β (r j)) (G.pull r' a) from rfl]
  apply Pass.batch _ ht
  exact h r' (hr.comp Sigma.fst) _ ((hs.add ht).comp Sigma.fst)

end

/-- Exactness outside target cuts, at high levels. -/
lemma Pass.ofTarget (B : Growth) (h : ∀ i J, B |u i| ≤ (J : ℕ) →
      ∃ T : ∀ q, (Y (i,q)).Space,
        (∀ q, (T q).rank ≤ rankFee (s i)) ∧
        ∀ e, G.J e = J → f (i,e) ≫ (T (G.q e)).π.over _ = 0) :
    G.Pass u R s f := by
  have k (i : I) (J : ℕ) : ∃ T : ∀ q, (Y (i,q)).Space,
      (B |u i| ≤ J → ∀ q, (T q).rank ≤ rankFee (s i)) ∧
      ∀ e, G.J e = J → f (i,e) ≫ (T (G.q e)).π.over _ = 0 := by
    by_cases le : B |u i| ≤ J
    · obtain ⟨T,h1,h2⟩ := h i J le
      exact ⟨T,fun _ => h1,h2⟩
    · refine ⟨fun _ => ⊤, by simp [le], fun _ _ => ?_⟩
      rw [ker_eq_top_iff.mp (Space.ker_π ⊤)]
      simp
  choose T c t using k
  let T' : Cuts Y := fun x => T x.1 x.2.1 x.2.2
  refine ⟨fun _ => ⊤,T',?_,B,fun x le => ⟨.top,c _ _ le _⟩⟩
  rw [show G.trim (fun _ => ⊤) T' f = 0 from ?_]
  · exact .zero
  · funext ⟨i,e⟩
    erw [trim,t i (G.J e) e rfl, Limits.comp_zero]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Web
