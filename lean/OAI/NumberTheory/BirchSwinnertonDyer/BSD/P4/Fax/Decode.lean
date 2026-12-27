module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Signal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.AdicDenom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Adic.Linear

/-!
# Decoding

To decode a coherent signal solving a linear system, suppose

* we have a seed at t, i.e. a Λ arrow matching the t-tower in
  the ultralength test;
* mod q (possibly q ≠ t), the system is monic.

Then that arrow solves the system (faithfulness at t), and the
system is monic in *all* the tests (lift up the tower at q, and
compare ranks). Thus the arrow matches the signal in all tests,
so it is integral (matching implies the adic map preserves unit
charts; then adic denominator criterion applies), and its
reductions match the signal at every level.

Then apply to multiple equations and unknowns (`demix`).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log P3 P3.Vol SharedCat Viewport

variable {R : Realization} {X Y Z : Raw R.A} {q : Nat.Primes} {x : Signal R X Y}

/-- Coherent towers are torsion-free. -/
public lemma Coherent.unscale (h : Coherent x) {k : ℕ} (pos : 0 < k)
    {f : X ⟶ Y} (e : ∀ p n, k • x p n = k • (red R p n).map f) :
    ∀ p n, x p n = (red R p n).map f := by
  intro p n
  refine (Synced.iff_compress standard (h p) f |>.mp (tuner_cancel pos.ne' ?_) n).symm
  rw [← standard.transmit_compress p, ← standard.transmit_nsmul, ← standard.transmit_nsmul]
  exact congrArg _ (funext (e p)).symm

lemma tuner_mono (f : X ⟶ Y) (h : Mono ((R.eye q 1).map f)) (p : Nat.Primes) :
    Mono ((tuner p _).map (R.evalLat.map f)) := by
  have hq : Mono ((tuner q _).map (R.evalLat.map f)) := by
    rw [eval_integral _ _ (R.integral_evalLat f)]
    apply Ultra.mono_arrow
    refine .of_forall fun n => Adic.Red.mono_map_pow ?_ ((R.evalLat.obj Y).tf_disc _ q.prop.pos) _
    rw [← pow_one q.val]
    exact mono_of_mono_fac (R.redIso_natural (q.val ^ 1) f)
  rw [← rk_eq_len_source_iff,rk_eval,len_eval] at hq ⊢
  exact hq

lemma receive_of_matching (c : Coherent x)
    {u : R.evalLat.obj X ⟶ R.evalLat.obj Y} (tame : u.IsTame)
    (all : ∀ p, (tuner p _).map u = standard.transmit p (x p)) :
    Receivable x := by
  have hu : u.Integral := u.integral_iff_factors.mpr fun p =>
    ⟨_,(Synced.iff_chart standard (c p) u).mp (all p)⟩
  obtain ⟨a,rfl⟩ := (R.W.evalA_range_iff u).mpr ⟨tame,hu⟩
  exact ⟨a,fun p => (Synced.iff_compress standard (c p) a).mp (all p)⟩

public theorem decode (f : Y ⟶ Z) (b : X ⟶ Z)
    (e : ∀ p n, x p n ≫ (red R p n).map f = (red R p n).map b)
    (c : Coherent x) (h : Mono ((R.eye q 1).map f))
    {t} (s : Seeded t x) :
    Receivable x := by
  have test p : standard.transmit p (x p) ≫ (tuner p _).map (R.evalLat.map f) =
      (tuner p _).map (R.evalLat.map b) := by
    rw [← standard.transmit_compress p f, ← standard.transmit_compress p b,
      ← standard.transmit_comp]
    exact congrArg _ (funext (e p))
  obtain ⟨g,hg⟩ := s
  have solution : audition g ≫ R.evalLat.map f = R.evalLat.map b := by
    apply (tuner t _).map_injective
    rw [Functor.map_comp,hg,test]
  apply receive_of_matching c (audition_tame g)
  intro p
  have := tuner_mono f h p
  apply (cancel_mono ((tuner p _).map (R.evalLat.map f))).mp
  rw [test,← Functor.map_comp,solution]

end BSD.P4.Fax

/-! ## Two channels, many equations -/

public section

namespace BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory P2 Log Limits

variable {R : Realization} {X Y Z : Raw R.A} {t q : Nat.Primes} {x y : Signal R X Y}

lemma Receivable.post (h : Receivable x) (a : Y ⟶ Z) : Receivable (post x a) := by
  obtain ⟨f,e⟩ := h
  exact ⟨f ≫ a, fun _ _ => by rw [Functor.map_comp,e]⟩

lemma Receivable.add (h : Receivable x) (k : Receivable y) : Receivable (x+y) := by
  obtain ⟨f,e⟩ := h
  obtain ⟨g,d⟩ := k
  exact ⟨f+g, fun _ _ => by rw [Functor.map_add,e,d]; rfl⟩

lemma post_add_signal (x y : Signal R X Y) (a : Y ⟶ Z) :
    post (x+y) a = post x a + post y a :=
  funext fun _ => funext fun _ => Preadditive.add_comp ..

variable {D E : Type*} [Category* D] [Preadditive D]
  (F : D ⥤ Raw R.A) [F.Additive]

omit [Preadditive D] [F.Additive] in
lemma post_seq {A B C : D} (x : Signal R X (F.obj A)) (a : A ⟶ B) (b : B ⟶ C) :
    post (post x (F.map a)) (F.map b) = post x (F.map (a ≫ b)) := by
  funext p n; unfold post
  rw [Functor.map_comp,Functor.map_comp,Category.assoc]

variable [HasBinaryBiproducts D]

private lemma collect {I : Type*} {A : D} {B : I → D} (a : ∀ i, A ⟶ B i)
    {x : Signal R X (F.obj A)} (rec : ∀ i, Receivable (post x (F.map (a i))))
    (s : Finset I) :
    ∃ U, ∃ f : A ⟶ U, Receivable (post x (F.map f)) ∧
      ∀ i ∈ s, ∃ g, f ≫ g = a i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A,0,⟨0,fun _ _ => by simp [post]⟩,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,f,r,e⟩ := ih
    refine ⟨_,biprod.lift (a i) f, ?_, fun j hj => ?_⟩
    · have h := ((rec i).post (F.map (biprod.inl (Y := V)))).add (r.post (F.map biprod.inr))
      rw [post_seq,post_seq] at h
      rw [biprod.lift_eq,F.map_add]
      refine (show post _ _ = _ from ?_) ▸ h
      funext p n
      simp [post,Preadditive.comp_add]
    · rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨_,biprod.lift_fst ..⟩
      · obtain ⟨g,hg⟩ := e _ hj
        exact ⟨biprod.snd ≫ g,by rw [biprod.lift_snd_assoc,hg]⟩


variable [Category* E] [Preadditive E]
    (G : D ⥤ E) [G.Additive]

/-- Decode one of two seeded channels using finitely many linear
combinations. Monicity may be tested in some auxiliary additive category,
e.g. a sensor test category over projectives, provided it implies
monicity in RAb after mod-q realization. -/
theorem demix {I : Type*} [Finite I] {A B : D} {U : I → D}
    (a : ∀ i, A ⟶ U i) (b : ∀ i, B ⟶ U i)
    (mono : ∀ {V W : D} (f : V ⟶ W), Mono (G.map f) → Mono ((R.eye q 1).map (F.map f)))
    {x : Signal R X (F.obj A)} {y : Signal R X (F.obj B)}
    (cx : Coherent x) (cy : Coherent y)
    (sx : Seeded t x) (sy : Seeded t y)
    (rec : ∀ i, Receivable (post x (F.map (a i)) + post y (F.map (b i))))
    (test : ∀ {T} (u : T ⟶ G.obj A) (v : T ⟶ G.obj B),
      (∀ i, u ≫ G.map (a i) + v ≫ G.map (b i) = 0) → u = 0 ∧ v = 0) :
    Receivable x := by
  let z : Signal R X (F.obj (A ⊞ B)) := post x (F.map biprod.inl) + post y (F.map biprod.inr)
  have r i : Receivable (post z (F.map (biprod.desc (a i) (b i)))) := by
    unfold z
    rw [post_add_signal, post_seq, post_seq,biprod.inl_desc,biprod.inr_desc]
    exact rec i
  let := Fintype.ofFinite I
  obtain ⟨V,f,⟨d,ed⟩,e⟩ := collect F _ r Finset.univ
  have mf : Mono (G.map f) := by
    refine Preadditive.mono_of_cancel_zero _ fun h hh => ?_
    obtain ⟨l,r⟩ := test (h ≫ G.map biprod.fst) (h ≫ G.map biprod.snd) (fun i => by
      obtain ⟨g,hg⟩ := e i (Finset.mem_univ _)
      rw [Category.assoc,Category.assoc, ← Preadditive.comp_add,
        ← G.map_comp, ← G.map_comp, ← G.map_add, ← biprod.desc_eq,← hg,G.map_comp,
        ← Category.assoc,hh,zero_comp])
    rw [← Category.comp_id h, ← G.map_id, ← biprod.total,G.map_add,
      G.map_comp,G.map_comp,Preadditive.comp_add,
      ← Category.assoc,l,zero_comp, zero_add, ← Category.assoc,r,zero_comp]
  have k : Receivable z := decode (F.map f) d (fun p n => (ed p n).symm)
    ((cx.post _).add (cy.post _)) (mono _ mf) ((sx.post _).add (sy.post _))
  have l : post z (F.map biprod.fst) = x := by
    unfold z
    rw [post_add_signal, post_seq,post_seq, biprod.inl_fst,biprod.inr_fst]
    funext p n
    simp [post]
  exact l ▸ k.post (F.map biprod.fst)

end BSD.P4.Fax

end
end OAI.NumberTheory.BirchSwinnertonDyer
