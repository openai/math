module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Spec
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Encoding
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Initial
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.TestExists
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.RegDesc
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Reduction
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.SmoothDescent
import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Construction.Extend
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty


noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Neron

open SFT PSpace

variable {B : Base} {A : AGp (Sp B.K)}
variable {X Y S : SFT B.X} {m : Model A X} {n : Model A Y}
variable {σ τ : Type} {q : Y.X ⟶ PSpace τ}
variable {z : X.X} {r : ℕ} {g : Fin r → X.X.Os z} {slot : σ → Fin r → τ}
variable {R : Type} [CommRing R]

lemma dvd_of_readout {φ : Fin r → X.X.Os z →+* R} (d : IsUnit (delta φ g))
    {T : τ → R} {π : R} (h : ∀ l a, π ∣ readout g slot (φ l) T a)
    (a : σ) (i : Fin r) : π ∣ T (slot a i) := by
  let M := Matrix.of (fun l j => φ l (g j))
  change π ∣ (T ∘ slot a) i
  rw [← Matrix.one_mulVec (T ∘ slot a), ← M.nonsing_inv_mul d, ← Matrix.mulVec_mulVec]
  change π ∣ ∑ l, M⁻¹ i l * readout g slot (φ l) T a
  exact Finset.dvd_sum fun l _ => dvd_mul_of_dvd_right (h l a) _

lemma unimod_of_readout {φ : X.X.Os z →+* R} {T : τ → R}
    (h : Unimod (readout g slot φ T)) : Unimod T := by
  unfold Unimod at *
  refine top_unique (h ▸ Ideal.span_le.mpr ?_)
  rintro _ ⟨a,rfl⟩
  exact Submodule.sum_mem _ fun i _ =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _))

lemma rep_readout {φ : X.X.Os z →+* R} {T T' : τ → R}
    {y : (PSpace τ).pt R} (hy : Rep y T) (hy' : Rep y T')
    {x : (PSpace σ).pt R} (hx : Rep x (readout g slot φ T)) :
    Rep x (readout g slot φ T') := by
  obtain ⟨u,rfl⟩ := hy.exists_unit_smul hy'
  convert hx.unit_smul u using 1
  ext
  simp only [readout,Pi.smul_apply,Finset.smul_sum,mul_smul_comm]

variable [IsLocalRing R]

/-- Regularity by exhibiting a projective representative which already works
at some test point centered here. The target is quasi-projective. -/
lemma Hor.reg_of_vec {Z : SFT B.X}
    (j : Y ⟶ Z) [IsOpenImmersion j.hom] {p : Z.X ⟶ PSpace σ}
    [IsClosedImmersion (prod.lift Z.π p)]
    [Flat X.π] {x : X.X} {f : Hor X Y} {D}
    (vec : f.Vec (j.hom ≫ p) (osPt x) D)
    (k : X.X.Os x →+* R) [IsLocalHom k] {s} (base : (osBase x).map k = s)
    {y : Y.pt s} (rep : Rep (embPt (j.hom ≫ p) y) (k ∘ D)) : f.Reg x := by
  have comm {T : Type} [CommRing T] {t : B.X.pt T} (z : Y.pt t) :
      embPt p (j.pt z) = embPt (j.hom ≫ p) z := (Scheme.pt.pt_comp ..).symm
  have v : (f.seq (ofHom j)).Vec p (osPt x) D := by
    intro _ _ _ _ φ h u
    rw [seq_app,ofHom_app,comm]
    exact vec φ h u
  obtain ⟨z,a,r⟩ := v.lift (osDense _) (unimod_of_map k rep.unimod)
  have e : mv k base z = j.pt y := embPt_injective p (by
    rw [embPt_mv,comm]
    exact (r.map k).unique rep)
  obtain ⟨w,rfl⟩ := (j.mem_range_pt z).mpr ⟨loc y,show _ = loc z by
    rw [← loc_pt, ← e,loc_mv]⟩
  exact ⟨w,(match_iff_post j w).mpr a⟩

lemma Model.match_self (n : Model A Y) {s : B.X.pt R} (y : Y.pt s) :
    (n.self.land n).Match y y := by
  intro _ _ _ _ k b u
  apply (n.rd u).injective
  rw [AH.rd_land,self_app]

variable {Z : SFT B.X} {j : X.prod X ⟶ Z} [IsOpenImmersion j.hom]
variable {p : Z.X ⟶ PSpace σ} [IsClosedImmersion (prod.lift Z.π p)]
variable [Flat (Y.prod X).π]

/-- At a successful readout at (y,x), addition Y×X ⇢ X is defined there. -/
lemma Works.reg (dec : Works m n (j.hom ≫ p) q g slot)
    {s : B.X.pt R} (y : Y.pt s) (x : X.pt s) (hx : loc x = z)
    {φ : X.X.Os z →+* R} (read : (X.X.ptOs z).map φ = x.val)
    {T} (hy : Rep (embPt q y) T) {u : (X.prod X).pt s}
    (good : Rep (embPt (j.hom ≫ p) u) (readout g slot φ T)) :
    (m.translate n.self).Reg (loc (pairPt y x)) := by
  -- Evaluate readout again on the stalk. Comparing at k gives the same
  -- representative up to unit factor; apply reg_of_vec.
  generalize e : loc (pairPt y x) = w
  suffices h : (shifts m n.self).Reg w by
    obtain ⟨a,r⟩ := h
    refine ⟨(fst _ _).pt a,?_⟩
    intro _ _ _ _ k b v
    rw [← pt_mv, ← r k b v,shifts,Hor.join_app,fst_pairPt]
  obtain ⟨base,eq⟩ := mv_osPt _ e
  have support : (pairPt y x).val.support = w := e
  let k := (pairPt y x).val.evalOs' w support
  have : IsLocalHom k := by
    change IsLocalHom ((pairPt y x).val.evalOs' w support)
    infer_instance
  let x' := (snd _ _).pt (osPt w)
  have xt : mv k base x' = x := by rw [← pt_mv,eq,snd_pairPt]
  have xz : loc x' = z := by rw [← loc_mv k base,xt,hx]
  have read' := x'.val.ptOs_map_evalOs' z xz
  have kφ : k.comp (x'.val.evalOs' z xz) = φ := Scheme.ptOs_map_injective _ (by
    rw [← Scheme.pt.map_map,read',read]
    exact congrArg Subtype.val xt)
  obtain ⟨T',r⟩ := exists_rep (embPt q ((fst _ _).pt (osPt w)))
  refine Hor.reg_of_vec j (dec n.self (osPt w) _ read' ((n.match_self _).vec r))
    k base (y := u) ?_
  rw [map_readout,kφ]
  exact rep_readout hy (by
    have h := r.map k
    rwa [← embPt_mv _ _ base, ← pt_mv,eq,fst_pairPt] at h) good

def Witness (m : Model A X) (n : Model A Y) (y : Y.X) : Prop :=
  ∃ w : (Y.prod X).X, (fst _ _).hom w = y ∧ (m.translate n.self).Reg w

variable {v : B.V} [Finite τ] [IsClosedImmersion (prod.lift Y.π q)]
variable [Smooth S.π]

/-- Decode a packet at a good sample over a point of S. -/
lemma decode (test : TestPoint m v z) (dom : Dominates q v slot)
    (dec : Works m n (j.hom ≫ p) q g slot) (f : AH S A)
    [IsDomain R] [UniqueFactorizationMonoid R]
    {s : B.X.pt R} (hs : Over v s) (prime : Prime hs.par) (d : HDense s)
    (a : S.pt s) (b : (X.power r).pt s)
    {φ : Fin r → X.X.Os z →+* R} (reads : Reads b φ)
    (top : ∀ i, FibTop (fst S X).hom (loc (pairPt a ((X.powerProj i).pt b))))
    (det : IsUnit (delta φ g)) :
    ∃ y, (f.land n).Match a y ∧ Witness m n (loc y) := by
  obtain ⟨T,vec,prim⟩ := (f.land n).exists_vec q d a
  -- Choose a readout nonzero modulo π, by dominance.
  obtain ⟨i,c,hc⟩ : ∃ i c, ¬ hs.par ∣ readout g slot (φ i) T c := by
    by_contra! h
    obtain ⟨l,hl⟩ := prim _ prime
    exact hl (dom hs d vec (dvd_of_readout det h) l)
  let x := (X.powerProj i).pt b
  have xz : loc x = z := reads.center test.top (by rwa [test.base]) i
  -- Both translations are defined.
  have sndz : (snd _ _).hom (loc (pairPt a x)) = z := by rw [← loc_pt,snd_pairPt,xz]
  obtain ⟨l,hl⟩ := (test.reg f _ (top i) sndz).atPt _ rfl
  obtain ⟨k,hk⟩ := (test.reg (-f) _ (top i) sndz).atPt _ rfl
  -- Hence the readout, being primitive, is unimodular, and so is T.
  have val := dec f (pairPt a x) (φ i) (by rw [snd_pairPt]; exact reads i)
    (T := T) (by rwa [fst_pairPt])
  have rep := val.rep (val.primitive hs prime ⟨c,hc⟩) d (hl.join hk)
  obtain ⟨y,matchY,hy⟩ := vec.lift d (unimod_of_readout rep.unimod)
  exact ⟨y,matchY,loc (pairPt y x),by rw [← loc_pt,fst_pairPt],
    dec.reg y x xz (reads i) hy rep⟩

omit [Smooth S.π] in
lemma Sample.over (h : Sample z g) (x : S.X) (hx : S.π x = X.π z) :
    ∃ b : (S.prod (X.power r)).X, (fst _ _).hom b = x ∧ FibTop (fst _ _).hom b ∧
      ∃ φ, Reads ((snd _ _).pt (osPt b)) φ ∧ IsUnit (delta φ g) := by
  obtain ⟨a,ha,ψ,reads,u⟩ := h
  obtain ⟨c,hc,rfl⟩ := Scheme.exists_preimage_of_isPullback (prod_pb ..) x a (hx.trans ha.symm)
  obtain ⟨b,le,hb,t⟩ := exists_fibTop (fst _ _).hom c
  obtain ⟨k,e,y⟩ := mv_osPt_le (fmap_le (snd _ _).hom le)
  obtain ⟨e',w⟩ := mv_osPt_hom (snd ..) b
  rw [← y,mv_mv] at w
  refine ⟨b,hb.trans hc,t,?_⟩
  rw [← w]
  exact ⟨_, reads.map _ _, by rw [← map_delta]; exact u.map _⟩

variable [Smooth X.π]

/-- Above a given vertical x in S, choose b in S×X^r:
start with a good sample and generize in the fiber.
Decoding over the stalk of b constructs the image of x,
and the extension descends by flatness (Hor.rel_pull_flat). -/
lemma Encoding.special (enc : Encoding m n (j.hom ≫ p) q)
    (f : AH S A) {x : S.X} (hx : S.π x = v.x) :
    ∃ y, (f.land n).Rel x y ∧ Witness m n y := by
  obtain ⟨z,r,g,slot,test,samp,dom,dec⟩ := enc v
  obtain ⟨b,rfl,t,φ,reads,det⟩ := samp.over x (hx.trans test.base.symm)
  rw [over_apply] at hx
  have c : HasCompactification Y := ⟨Y,𝟙 Y,τ,inferInstance,q,
    inferInstanceAs (IsOpenImmersion (𝟙 _)),inferInstance⟩
  refine (decode test dom dec f (overOs hx) (os_prime hx) (osDense _)
    ((fst _ _).pt (osPt b)) _ reads ?_ det).elim
    fun _ h => ⟨_,Hor.rel_pull_flat c _ h.1,h.2⟩
  intro i
  have : Flat (prodMap (𝟙 S) (X.powerProj i)).hom :=
    MorphismProperty.of_isPullback (isPullback_id_prodMap ..).flip inferInstance
  have tb := t.map (prodMap (𝟙 S) (X.powerProj i)).hom
    (g := (fst _ _).hom) (by rw [prodMap_fst_hom]; simp)
  rw [← loc_osPt b, ← loc_pt,prodMap_pt] at tb
  simpa using tb

lemma Encoding.reg (enc : Encoding m n (j.hom ≫ p) q)
    (f : AH S A) (x : S.X) : (f.land n).Reg x := by
  rcases B.generic_or_v (S.π x) with h|⟨v,h⟩
  · exact Hor.reg_horiz _ h
  · obtain ⟨_,r,_⟩ := enc.special f h
    exact r.reg

/-- Near a point witnessed to have regular addition,
Y×X is locally a retract of X×X over X. -/
lemma Encoding.smooth (enc : Encoding m n (j.hom ≫ p) q)
    {y : Y.X} (h : Witness m n y) : Y.π.SmoothAt y := by
  -- Difference map d extends by regularity already proved.
  let f := m.self.pre (fst X X) + -(m.self.pre (snd X X))
  obtain ⟨d,eq⟩ := Hor.exists_hom _ (enc.reg f)
  let D := SFT.pair d (snd X X)
  have : Smooth (D.hom ≫ (snd Y X).hom) := by
    rw [← comp_hom,pair_snd]
    infer_instance
  obtain ⟨w,rfl,x,t⟩ := h
  -- The stalk lifts along D.
  have e : D.pt (pairPt x ((snd _ _).pt (osPt w))) = osPt w := by
    rw [pair_pt,snd_pairPt]
    refine prod_pt_ext ?_ (snd_pairPt ..)
    rw [fst_pairPt]
    refine (osDense _).ext ?_
    intro _ _ _ _ φ k u
    apply (n.rd u).injective
    rw [← pt_mv, ← Hor.ofHom_app _ u, eq, AH.rd_land,mv_pair, ← t φ k u, ← pt_mv, ← pt_mv]
    simp [f]
  -- Thus smooth over X there, so smooth downstairs.
  exact (prod_pb ..).smoothAt_of_flat (Y.π.fpAt _)
    (Scheme.Hom.smoothAt_of_ptOs D.hom ((snd Y X).hom.fpAt _)
      _ (congrArg Subtype.val e))

lemma Encoding.target [Smooth A.alg.π] (enc : Encoding m n (j.hom ≫ p) q) :
    Target Y := by
  intro S _ g x
  obtain ⟨f,rfl⟩ := AH.surjective n g
  rcases B.generic_or_v (S.π x) with h|⟨v,h⟩
  · obtain ⟨y,r⟩ := enc.reg f x
    exact ⟨y,r,n.smooth_horizontal (by rw [base_loc, support_osBase,h])⟩
  · obtain ⟨_,⟨y,r,rfl⟩,w⟩ := enc.special f h
    exact ⟨y,r,enc.smooth w⟩

lemma hasTarget [Resolution.Available] [AGp.DualTheory] (a : A.AbVar) :
    HasTarget A := by
  obtain ⟨X,m,_,weak,Z,j,ι,fin,p,o,c,_⟩ := initial_model a
  obtain ⟨Y,n,τ,fin',q,_,cl,enc⟩ := encoding a m (j.hom ≫ p)
    (m.exists_testPoint weak ⟨Z,j,ι,fin,p,o,c⟩)
  have := a.smooth
  have := closed_twin p
  have : Flat (Y.prod X).π := by rw [← (fst Y X).over]; infer_instance
  have : twin (j.hom ≫ p) = (prodMap j j).hom ≫ twin p := by
    unfold twin joinP
    rw [prod.comp_lift_assoc,prodMap_fst_hom_assoc,prodMap_snd_hom_assoc]
  rw [this] at enc
  exact ⟨Y,n,⟨τ,fin',q,cl⟩,enc.target⟩

public instance existence [AGp.DualTheory] [Resolution.Available] : Neron :=
  of_target
    (fun _ _ a n hn => (AGp.DualTheory.mul a n hn).surj)
    (fun _ _ => hasTarget)

end OAI.AlgebraicGeometry.FunctionFieldBSD.Neron
