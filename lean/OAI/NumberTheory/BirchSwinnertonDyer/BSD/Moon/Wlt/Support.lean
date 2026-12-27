module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Wlt.Incidence
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.EtBC
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Cohom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.TensorTwist
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Support
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Criteria
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Projection

/-!
# A support piece and purity

For closed support, take the support piece of an object (shadow):
coreflection onto objects supported there. This is simply the fiber
of the unit for the open inclusion; it restricts to smaller opens.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

public noncomputable section

namespace BSD.Moon.Wlt

open CategoryTheory Limits Box Plate Function

variable {p : Nat.Primes} {X Y Z : Land} {A B : Box X} {m n : ℤ}

/-- Isomorphic by some arrow of degree n from A to B. -/
@[expose] def StepBy (A B : Box X) (n : ℤ) : Prop :=
  ∃ u : A ⟶ B, Deg n u ∧ IsIso u

lemma step {u : A ⟶ B} [IsIso u] (du : Deg n u) : StepBy A B n :=
  ⟨u,du, inferInstance⟩

namespace StepBy

lemma refl (A : Box X) : StepBy A A 0 := step (deg_id _)

lemma cast (h : StepBy A B n) (e : n=m) : StepBy A B m := e ▸ h

lemma rev (h : StepBy A B n) : StepBy B A (-n) := by
  obtain ⟨u,du,iu⟩ := h
  exact step du.inv

lemma thenStep {C : Box X} (h : StepBy A B n) (k : StepBy B C m) :
    StepBy A C (n+m) := by
  obtain ⟨u,du,iu⟩ := h
  obtain ⟨v,dv,iv⟩ := k
  exact step (du.comp dv)

lemma toR (h : StepBy A B n) (f : X ⟶ Y) :
    StepBy (R f A) (R f B) n := by
  obtain ⟨u,du,iu⟩ := h
  exact step (du.rm f)

lemma toLeft (h : StepBy A B n) {f : X ⟶ Y} (hf : Et f) :
    StepBy (left hf A) (left hf B) n := by
  obtain ⟨u,du,iu⟩ := h
  exact step (du.lm hf)

lemma toPull (h : StepBy A B n) (f : Y ⟶ X) :
    StepBy (pull f A) (pull f B) n := by
  obtain ⟨u,du,iu⟩ := h
  exact step (du.pb f)

lemma toTwist (h : StepBy A B n) (v : X.Inv p) (i : ℤ) :
    StepBy (twist v i A) (twist v i B) n := by
  obtain ⟨u,du,iu⟩ := h
  exact step (du.whiskerLeft p _)

lemma acyclic (h : StepBy A B n) (x : X.Pt) (b : ∀ t : B.H.stalk x, t = 0) :
    ∀ t : A.H.stalk x, t = 0 := by
  obtain ⟨u,du,iu⟩ := h
  intro t
  apply (bij_Hmap u x).injective
  rw [map_zero]
  exact b _

end StepBy

variable {f : X ⟶ Y}

lemma supported_to_left (hf : Op f) {s : Set Y.Pt} (h : Supported A (f ⁻¹' s)) :
    Supported (left hf.et A) s := by
  intro y hy
  by_cases m : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := m
    have := isIso_lunit_op hf A
    exact (step (deg_lunit hf.et A)).rev.acyclic x (h x hy)
  exact supported_left hf.et A y m

/-- Coreflection into objects supported on s. -/
structure Shadow {W : Box X} (s : Set X.Pt) (u : W ⟶ A) : Prop where
  deg : Deg 0 u
  loc : Supported W s
  bij (T : Box X) (t : Supported T s) : Bijective (fun g : T ⟶ W => g ≫ u)

/-- Compatible with restriction to opens. -/
lemma Shadow.restrict {W : Box X} {s : Set X.Pt} {u : W ⟶ A}
    (h : Shadow s u) {o : Y ⟶ X} (ho : Op o) :
    Shadow (o ⁻¹' s) (pb o u) where
  deg := h.deg.pb _
  loc y hy := h.loc _ hy
  bij T t := by
    have fac : (fun g : T ⟶ pull o W => g ≫ pb o u) =
        (ladj ho.et).symm ∘ (fun g => g ≫ u) ∘ ladj ho.et := by
      ext g
      rw [comp_apply, comp_apply, ← ladj_naturality_right, AddEquiv.symm_apply_apply]
    rw [fac]
    exact (ladj ho.et).symm.bijective.comp
      ((h.bij _ (supported_to_left ho t)).comp (ladj ho.et).bijective)

lemma shadow_triangle {W : Box X} {u : W ⟶ A} {j : Y ⟶ X} (hj : Op j)
    {v : R j (pull j A) ⟶ W} (h : Triangle u (runit j A) v) :
    Shadow (Set.range j)ᶜ u where
  deg := h.df
  loc := by
    rw [supported_compl_range, ← (h.pb j).les.rotate.isIso_iff]
    have := isIso_rev_op hj (pull j A)
    rw [← isIso_comp_right_iff _ (rev j (pull j A)), pb_runit_rev]
    infer_instance
  bij T t := by
    refine (h.les.add_post T).bijective_iff.mpr fun _ => (adj j).symm.injective ?_
    exact (supported_compl_range.mp t).eq_of_src _ _

/-- Universal mapping property indexed by coefficients on Z. -/
lemma Shadow.closed {W : Box X} {u : W ⟶ A} {c : Z ⟶ X} (hc : Cl c)
    (h : Shadow (Set.range c) u) :
    ∃ v : R c (pull c W) ⟶ A, Deg 0 v ∧
      ∀ T : Box Z, Bijective (fun g : T ⟶ pull c W ↦ rm c g ≫ v) := by
  have := h.loc.isIso_runit hc
  refine ⟨inv (runit c W) ≫ u, (deg_runit c W).inv.comp h.deg, fun T ↦ ?_⟩
  have : IsIso (rev c T) := isIso_rev_cl hc T
  have a := ((h.bij _ (supported_R_cl hc T)).comp (bij_post _ (inv (runit c W)))).comp
    ((adj c).bijective.comp (bij_pre (rev c T) _))
  simpa [Function.comp_def, adj_naturality_right] using a

variable {c : Z ⟶ X} {v : Y.Inv p}

/-- Compatible left adjunctions over Y for push of T along c (and then along f),
versus for T itself (along the composite).
We record a case where the discrepancy is a Tate twist and shift
(as for a codimension-one closed immersion of charts).
-/
structure DualEye (v : Y.Inv p) (c : Z ⟶ X) (f : X ⟶ Y) where
  d : ℤ
  M (T : Box Z) : Box Y
  prim {T : Box Z} (ht : Primary p T) : Primary p (M T)
  e {T : Box Z} (ht : Primary p T) : R c T ⟶ pull f (M T)
  r {T : Box Z} (ht : Primary p T) : T ⟶ pull (c ≫ f) (twist v (-1) (M T))
  ce {T : Box Z} (ht : Primary p T) : Cocart f (e ht) d
  cr {T : Box Z} (ht : Primary p T) : Cocart (c ≫ f) (r ht) (d-2)
  compatibility {T T' : Box Z} (ht : Primary p T) (hu : Primary p T') (u : T ⟶ T') :
    ∃ n : M T ⟶ M T',
      rm c u ≫ e hu = e ht ≫ pb f n ∧
      u ≫ r hu = r ht ≫ pb (c ≫ f) (Tate v (-1) ◁[p] n)

namespace DualEye

variable {T T' : Box Z} {G : Box Y} (eye : DualEye v c f)

/-- Purity isomorphism in its Hom form. -/
@[expose] def mate (ht : Primary p T) (g : R c T ⟶ pull f G) :
    T ⟶ pull (c ≫ f) (twist v (-1) G) :=
  eye.r ht ≫ pb (c ≫ f) (Tate v (-1) ◁[p] (eye.ce ht).desc g)

lemma deg_mate (ht : Primary p T) {g : R c T ⟶ pull f G} (dg : Deg 0 g) :
    Deg (-2) (eye.mate ht g) :=
  ((eye.cr ht).deg.comp ((((eye.ce ht).deg_desc dg).whiskerLeft p _).pb _)).cast (by omega)

lemma bij_mate (ht : Primary p T) (hG : Primary p G) :
    Bijective (eye.mate (G:=G) ht) :=
  ((eye.cr ht).bij _).comp
    ((twist_bijective v (-1) (eye.prim ht) hG).comp (eye.ce ht).equiv.bijective)

lemma natural (ht : Primary p T) (hu : Primary p T') (u : T ⟶ T')
    (g : R c T' ⟶ pull f G) :
    eye.mate ht (rm c u ≫ g) = u ≫ eye.mate hu g := by
  obtain ⟨n,en,rn⟩ := eye.compatibility ht hu u
  have e : (eye.ce ht).desc (rm c u ≫ g) = n ≫ (eye.ce hu).desc g := by
    rw [(eye.ce ht).desc_eq_iff, pb_comp, ← Category.assoc (eye.e ht), ← en,
      Category.assoc (rm c u), Cocart.desc_fac]
  unfold mate
  rw [← Category.assoc u, rn, Category.assoc (eye.r ht), e, whiskerLeft_comp, pb_comp]

end DualEye

/-- Closed purity by testing on coefficients supported on c. -/
lemma Shadow.purity {G : Box Y} (eye : DualEye v c f) (hc : Cl c)
    {W : Box X} {u : W ⟶ pull f G} (h : Shadow (Set.range c) u)
    (w : Primary p W) (g : Primary p G) :
    StepBy (pull c W) (pull (c ≫ f) (twist v (-1) G)) (-2) := by
  obtain ⟨q,dq,b⟩ := h.closed hc
  let s := eye.mate (w.pull c) q
  refine ⟨s, eye.deg_mate _ dq, ?_⟩
  have bs (T : Box Z) (t : Primary p T) :
      Bijective (fun u : T ⟶ pull c W => u ≫ s) := by
    have h := (eye.bij_mate t g).comp (b T)
    simpa only [Function.comp_def, eye.natural t (w.pull c)] using h
  obtain ⟨t,ht⟩ := (bs _ ((primary_twist v (-1) G).pull _)).surjective (𝟙 _)
  dsimp only at ht
  exact ⟨t, (bs _ (w.pull _)).injective (by rw [Category.assoc s, ht]; simp), ht⟩

variable {V U H : Land} {j : V ⟶ X} {o : U ⟶ X}

@[expose] def HasEyes (v : Y.Inv p) : Prop :=
  ∀ {X Z : Land} {f : X ⟶ Y} {c : Z ⟶ X} {d : ℕ},
    Cl c → Chart (d+1) f → Chart d (c ≫ f) → Nonempty (DualEye v c f)

lemma Shadow.restrict_pad {W : Box X} {u : W ⟶ A} (h : Shadow (Set.range j)ᶜ u)
    {c : H ⟶ U} (pad : Pad f j o c) :
    Shadow (Set.range c) (pb o u) := by
  rw [show Set.range c = o ⁻¹' (Set.range j)ᶜ from Set.ext pad.range]
  exact h.restrict pad.op

lemma Shadow.pad {G : Box Y} (eyes : HasEyes v)
    {W : Box X} {u : W ⟶ pull f G} (h : Shadow (Set.range j)ᶜ u)
    (w : Primary p W) (g : Primary p G)
    {c : H ⟶ U} (pad : Pad f j o c) :
    StepBy (pull (c ≫ o) W) (pull (c ≫ o ≫ f) (twist v (-1) G)) (-2) := by
  obtain ⟨d,p1,p2⟩ := pad.chart
  obtain ⟨eye⟩ := eyes pad.cl p1 p2
  exact (h.restrict_pad pad).purity eye pad.cl (w.pull o) g

/-- Local computation suffices globally: if the coefficient
(twisted) lives on one pad, so does W. -/
lemma Shadow.pads {G : Box Y} (eyes : HasEyes v) (pads : Pads f j)
    {W : Box X} {u : W ⟶ pull f G} (h : Shadow (Set.range j)ᶜ u)
    (w : Primary p W) (g : Primary p G)
    {c : H ⟶ U} (pad : Pad f j o c)
    (z : Supported (pull f (twist v (-1) G)) (Set.range o)) :
    StepBy W (left pad.op.et (R c (pull (c ≫ o ≫ f) (twist v (-1) G)))) (-2) := by
  have ww : Supported W (Set.range o) := by
    intro x hx
    by_cases hr : x ∈ Set.range j
    · exact h.loc x (by simpa)
    obtain ⟨_,_,a,b,p,y,rfl⟩ := pads x hr
    obtain ⟨t,rfl⟩ := (p.range y).mpr hr
    exact (h.pad eyes w g p).acyclic t (z _ hx)
  have := ww.isIso_lev pad.op
  have := (h.restrict_pad pad).loc.isIso_runit pad.cl
  exact (step (deg_lev pad.op.et W)).rev.thenStep
    (((step (deg_runit c (pull o W))).thenStep ((h.pad eyes w g pad).toR c)).toLeft pad.op.et)

end BSD.Moon.Wlt

end

namespace BSD.Moon.Wlt

open CategoryTheory Box

variable {p : Nat.Primes} {X Y Z : Land} (v : Y.Inv p)
  {f : X ⟶ Y} {c : Z ⟶ X}

include v

private lemma convert_K (hc : Proper c) (hf : Compact f) (hg : Compact (c ≫ f)) :
    Nonempty (Upgrade (Primary p) (K! (c ≫ f)) (fun T => K! f (R c T))
      (fun u => km (c ≫ f) u) (fun u => km f (rm c u))) := by
  let a := K_comp v hf hg
  let b := K_proper (v.pull f) hc
  exact ⟨{
    go := fun h => a.go h ≫ km f (b.go h)
    deg := fun h => (a.deg h).comp ((b.deg h).km f)
    iso := fun _ => inferInstance
    natural := fun h _ _ => by
      rw [a.natural_assoc h, ← km_comp, b.natural h, km_comp, Category.assoc]
  }⟩

private lemma convert_eye (hc : Proper c) (hf : Compact f) (hg : Compact (c ≫ f))
    {m n : ℤ} (eq : m = -1+n) :
    Nonempty (Upgrade (Primary p)
      (fun T => twist v m (K! (c ≫ f) T))
      (fun T => twist v (-1) (twist v n (K! f (R c T))))
      (fun u => Tate v m ◁[p] km (c ≫ f) u)
      (fun u => Tate v (-1) ◁[p] Tate v n ◁[p] km f (rm c u))) := by
  subst m
  obtain ⟨a⟩ := convert_K v hc hf hg
  refine ⟨{
    go := fun h => Tate v _ ◁[p] a.go h ≫ inv (twistAdd v (-1) n _)
    deg := fun h => ((a.deg h).whiskerLeft p _).comp (deg_twistAdd ..).inv
    iso := fun _ => inferInstance
    natural := fun h _ _ => ?_
  }⟩
  rw [← whiskerLeft_comp_assoc, a.natural h, whiskerLeft_comp_assoc, Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, twistAdd_natural, IsIso.inv_hom_id_assoc]

public lemma eyes : HasEyes v := by
  intro X Z f c d cl hf hg
  let n := ((d+1 : ℕ) : ℤ)
  obtain ⟨q⟩ := convert_eye v cl.proper hf.compact hg.compact
    (show (d:ℤ) = -1 + n by dsimp [n]; omega)
  refine ⟨{
    d := 2*n
    M := fun T => twist v n (K! f (R c T))
    prim := fun _ => primary_twist _ _ _
    e := fun h => bieye v hf (h.R c)
    r := fun h => bieye v hg h ≫ pb (c ≫ f) (q.go h)
    ce := fun h => bieye_cocart v hf (h.R c)
    cr := fun h => ((bieye_cocart v hg h).base₀ (q.deg h)).cast (by dsimp [n]; omega)
    compatibility := fun h k u => ⟨_,(bieye_natural v hf (h.R c) (k.R c) _).symm, ?_⟩
  }⟩
  rw [← bieye_natural_assoc v hg h, Category.assoc (bieye v hg h),
    ← pb_comp, q.natural h, pb_comp]

public lemma pure {d : ℕ} (hf : Chart (d+1) f) (hc : Chart d (c ≫ f))
    (cl : Cl c) {U : Land} {j : U ⟶ X} (op : Op j)
    (compl : Set.range c = (Set.range j)ᶜ)
    {G : Box Y} (g : Primary p G) {W : Box X} {u : W ⟶ pull f G} {t}
    (h : Triangle u (runit j (pull f G)) t) :
    StepBy W (R c (pull (c ≫ f) (twist v (-1) G))) (-2) := by
  have s := shadow_triangle op h
  rw [← compl] at s
  obtain ⟨eye⟩ := eyes v cl hf hc
  have w := h.primary_left (g.pull _) (((g.pull _).pull j).R j)
  have := s.loc.isIso_runit cl
  exact (step (deg_runit c _)).thenStep ((s.purity eye cl w g).toR _)

end BSD.Moon.Wlt

end OAI.NumberTheory.BirchSwinnertonDyer
