module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Open
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GabberTheorem.Affine

/-!
# Zariski locally split band: bundles near finitely many points

On an affine, if lines with the correct charge exist locally, we can
get a bundle on a neighborhood of any finite set by induction. To
add one point where we have a line:
* Shrink the domain of the old bundle, and separately that of the
  line, so that the nth tensor powers are trivial.
* On the affine intersection, the bundle after untwisting therefore
  has trivial nth tensor power.
* By our cyclic argument a multiple of it is free. Hence we can glue
  suitable multiples.
-/

@[expose] public noncomputable section

open _root_.AlgebraicGeometry Scheme TB Matrix
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
variable {X : Scheme.{0}}
variable {i j : Type} [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]

open CategoryTheory

variable {Y : Scheme.{0}}

def Mo.pull (f : Y ⟶ X) : Mo X →* Mo Y where
  toFun := Quotient.map (fun a => obj (a.bundle.pull f))
    (fun _ _ h => Isomorphic.pull h f)
  map_one' := congrArg mo (pull_one (i := Unit) f)
  map_mul' := (Quotient.inductionOn₂ · · (fun a b =>
    congrArg mo (pull_tensor a.bundle b.bundle f)))

def Root (A : X.TB i) (n : ℕ) := mo A ^ n = free X i ^ n

lemma pull_free (f : Y ⟶ X) : Mo.pull f (free X i) = free Y i :=
  congrArg mo (pull_one f)

variable {n : ℕ}

lemma Root.pull {A : X.TB i} (h : Root A n) (f : Y ⟶ X) : Root (A.pull f) n := by
  have := congrArg (Mo.pull f) h
  rw [map_pow,map_pow,pull_free] at this
  exact this

lemma Root.tw {A : X.TB i} (h : Root A n) {L : X.TL} (e : Root L.bundle n) :
    Root (A.tw L) n := by
  rw [Root, ← mo_eq.mpr (tensor_bundle ..), mo_tensor,mul_pow,e,h]
  rw [show free X Unit = 1 from rfl,one_pow,mul_one]

lemma root_near [X.IsQuasiAffine] {A : X.TB i} {g} (ha : A.Charge g) (hg : g^n = 1)
    {S : Set X} (hf : S.Finite) :
    ∃ U : X.Opens, S ⊆ U ∧ Root (A.pull U.ι) n := by
  let j := Fin (Fintype.card i ^ n)
  obtain ⟨B,e,b⟩ := attain (j := j) ha n (Fintype.card_fin _)
  rw [hg] at b
  obtain ⟨U,u,h⟩ := free_near b hf
  refine ⟨U,u,?_⟩
  change (Mo.pull U.ι (mo A)) ^ n = _
  rw [←map_pow, ←e, ← free_pow (j := j) n (Fintype.card_fin _)]
  exact mo_eq.mpr h

variable [IsAffine X]

open OAI.NumberTheory.Transcendence

lemma refine_open (f : Y ⟶ X) [IsOpenImmersion f] {S : Set X} (hf : S.Finite)
    (h : S ⊆ Set.range f) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ S ⊆ U ∧ ∃ d : (U : Scheme) ⟶ Y, d ≫ f = U.ι := by
  obtain ⟨U,a,u,e⟩ := LineBundle.isAmple_one.exists_affine_finite hf
    (show S ⊆ f.opensRange from h)
  exact ⟨_,a,u,_,IsOpenImmersion.lift_fac _ _ (by rw [Opens.range_ι]; exact e)⟩

lemma refine_root (f : Y ⟶ X) [IsOpenImmersion f] {S : Set X} (hf : S.Finite)
    (h : S ⊆ Set.range f) {A : Y.TB i} {g} (ha : A.Charge g) (hg : g^n = 1) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ S ⊆ U ∧
      ∃ d : (U : Scheme) ⟶ Y, d ≫ f = U.ι ∧ Root (A.pull d) n := by
  obtain ⟨V,av,v,d,e⟩ := refine_open f hf h
  have : IsAffine (V : Scheme) := av
  obtain ⟨W,w,r⟩ := root_near (ha.pull d) (n := n) (by rw [←map_pow,hg,map_one])
    (hf.preimage V.ι.isOpenEmbedding.injective.injOn)
  obtain ⟨U,a,u,j,rj⟩ := refine_open (W.ι ≫ V.ι) hf
    (fun x hx => ⟨⟨⟨x,v hx⟩,w hx⟩,rfl⟩)
  refine ⟨_,a,u,j ≫ W.ι ≫ d,by rw [Category.assoc,Category.assoc,e,rj],?_⟩
  rw [pull_comp,pull_comp]
  exact r.pull j

variable {U V : X.Opens} {g : X.Gerb}

lemma pair [Nonempty i] (hn : 1 < n)
    (au : IsAffineOpen U) (av : IsAffineOpen V)
    {A : Tw U i} (ha : A.Charge (band g U)) (ra : Root A n)
    (L : V.toScheme.TL) (l : L.curv = (band g V)⁻¹) (rl : Root L.bundle n) :
    ExistsOn g (U ⊔ V) := by
  have : IsAffine (↑(U ⊓ V) : Scheme) := au.inf av
  let B := res (inf_le_left (b := V)) A
  let D := (inc (inf_le_right (a := U))).tlMap L
  have neut : (B.tw D).Neutral := by
    have h := (charge_res (inf_le_left (b := V)) ha).tw D
    rwa [show D = _ from rfl,Hom.curv_tlMap,l,map_inv,res_band,mul_inv_cancel] at h
  have root : Root (B.tw D) n :=
    (ra.pull _).tw (by simpa only [D,TL.pull_bundle] using rl.pull (inc (inf_le_right (a := U))))
  obtain ⟨p,_,_,_,e⟩ := power_multiple affine_factors neut hn root
  have t := Charge.tw (neutral_one (i := p × i)) L⁻¹
  rw [one_mul,map_inv,l,inv_inv] at t
  refine binary (ha.copies p) t ?_
  rw [overlap₁,res,pull_copies,overlap₂,res,pull_tw,pull_one,map_inv]
  have := e.tw D⁻¹
  rwa [← tw_copies,tw_tw,mul_inv_cancel,tw_one] at this

omit [IsAffine X] in
lemma exists_bot (g : X.Gerb) : ExistsOn g ⊥ := by
  refine existsOn (A := (1 : Tw (⊥ : X.Opens) Unit)) ?_
  have : band g ⊥ = 1 := Gerb.ext (R2.ext fun p => False.elim p.center.property)
  rw [this]
  exact neutral_one

lemma semilocal (hn : 1 < n) (hg : g^n = 1)
    (split : ∀ x : X, ∃ (Y : Scheme.{0}) (f : Y ⟶ X), IsOpenImmersion f ∧
      x ∈ Set.range f ∧ ∃ T : Y.TL, T.curv = f.gerbMap g)
    {S : Set X} (hf : S.Finite) :
    ∃ U : X.Opens, S ⊆ U ∧ ExistsOn g U := by
  induction S,hf using Set.Finite.induction_on with
  | empty => exact ⟨⊥,Set.empty_subset _,exists_bot _⟩
  | @insert x S _ hf ih =>
    obtain ⟨W,w,i,_,_,_,A,h⟩ := ih
    obtain ⟨U,au,u,d,e,r⟩ := refine_root (n := n) W.ι hf (by rwa [W.range_ι]) h
      (by rw [band, ← map_pow,hg,map_one])
    obtain ⟨Y,f,_,fx,T,t⟩ := split x
    obtain ⟨V,av,v,k,p,r'⟩ := refine_root (n := n) f (Set.finite_singleton x)
      (Set.singleton_subset_iff.mpr fx) T⁻¹.charge_bundle
      (by rw [map_inv,t,inv_pow, ← map_pow,hg,map_one,inv_one])
    refine ⟨U ⊔ V,Set.insert_subset (Or.inr (v rfl)) (fun _ s => Or.inl (u s)),
      pair hn au av ?_ r (k.tlMap (T⁻¹)) ?_ ?_⟩
    · rw [band, ← e,Hom.gerbMap_comp]
      exact h.pull d
    · rw [Hom.curv_tlMap,map_inv,t,map_inv, ← Hom.gerbMap_comp,p]
    · rwa [← TL.pull_bundle]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Gabber
