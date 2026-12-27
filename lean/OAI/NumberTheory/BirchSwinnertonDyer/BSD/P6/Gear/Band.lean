module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Route.Input
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Ampli
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Drive

/-!
# Amplifying and polishing

`Gear.Ampli.bind` changes the presentation of each negative term
to the amplified one. This conjugates each piece of tie data
by an isomorphism at soft cuts. For compatibility with
adjacent-depth maps and with motion we make it via an even
more rigid isomorphism (`trim`), using the levelwise
(vertical) nature of the amplification.

For positive terms, we also implement amplification, as well
as the static-differential-plus-delay property by inspecting
the cellular incidence formula in driven frames.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open CategoryTheory BSD.Bound BSD.P3.Vol

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C] [CostLinear ℝ C]
variable {W : C}

open Motion Route SharedCat Log

namespace Gear.Ampli

section
variable {I : Type*} {b : PBase W I} {X Y : PCat b} {d e : PLevel b.u}

def Levelwise (f : X ⟶ Y) : Prop :=
  ∀ i r c, (Y.l i).d r ≠ (X.l i).d c → f.floor i r c = 0

lemma joins (f : X ⟶ Y) (hf : Levelwise f) (h : d ≤ e) :
    X.cutπ d e ≫ f.cut e e = f.cut d d ≫ Y.cutπ d e := by
  rw [PCat.cutπ_cut _ h]
  symm
  refine Proj.Hom.ext ?_
  change Y.e.cut d e * f.floor.cut d d = f.floor.cut d e
  rw [PMatrix.cut_mul_right_of_depth _ _ hf le_rfl, f.e_floor]

def trim (k : X ≅ Y) (h : Levelwise k.hom) (i : Levelwise k.inv) (d : PLevel b.u) :
    X.cut d ≅ Y.cut d where
  hom := k.hom.cut _ _
  inv := k.inv.cut _ _
  hom_inv_id := by
    rw [← PCat.cut_comp _ _ (PMatrix.respects_of_depth _ i le_rfl), k.hom_inv_id]
    rfl
  inv_hom_id := by
    rw [← PCat.cut_comp _ _ (PMatrix.respects_of_depth _ h le_rfl), k.inv_hom_id]
    rfl

end

variable {l : Region W} {p : Place → End W}
variable (A : Ampli l.stage p) (X : PCat l.stage)

abbrev over := l.stage.toD.mapIso (A.iso X)

lemma here : Levelwise (A.over X).hom :=
  fun i => (A.vertical_go X.vertical).depth i.1

lemma there : Levelwise (A.over X).inv :=
  fun i => (A.vertical_back X.vertical).depth i.1

def hard : l.plain X ≅ l.plain (A.amp X) :=
  l.hard.mapIso (trim _ (A.here X) (A.there X) l.stage.depth)

def change : l.soft X ≅ l.soft (A.amp X) :=
  (l.static false).mapIso (A.hard X)

@[reassoc] lemma adjHom :
    l.ι X ≫ l.up.map (A.change X).hom =
      (A.change X).hom ≫ l.ι (A.amp X) := by
  have h := joins _ (A.here X) (show l.stage.depth ≤ l.stage.nextDepth from fun _ => Nat.le_succ _)
  have e := congrArg l.stage.Pos.embed.map h
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

@[reassoc] lemma adjInv :
    l.ι (A.amp X) ≫ l.up.map (A.change X).inv =
      (A.change X).inv ≫ l.ι X := by
  rw [← cancel_epi (A.change X).hom, Iso.hom_inv_id_assoc, ← adjHom_assoc,
    ← Functor.map_comp, Iso.hom_inv_id, l.up.map_id, Category.comp_id]

section
variable {b c : Region W} (j : l.Joint c b)

lemma up {L L' : (l.pm false).Cat} {M M' : (c.pm false).Cat} (f : L ⟶ L') (g : M ⟶ M') :
    b.up.map (j.k.map f g) = j.k.map (l.up.map f) (c.up.map g) :=
  j.k.reindex_map (p := Prod.map id Nat.succ) j.k l.stage.adj.re c.stage.adj.re b.stage.adj.re f g

lemma upCo {L L' : (l.pm false).Cat} {M M' : (c.pm false).Cat}
    {V : b.Vacuum Place.cost}
    (x : V.softD ⟶ j.k.obj L M) (f : L ⟶ L') (g : M ⟶ M') :
    j.upCo (x ≫ j.k.map f g) =
      j.upCo x ≫ j.k.map (l.up.map f) (c.up.map g) := by
  unfold Region.Joint.upCo
  rw [Functor.map_comp, up j]

lemma upEv {L L' : (l.pm false).Cat} {M M' : (c.pm false).Cat}
    {V : b.Vacuum Place.cost}
    (f : L ⟶ L') (g : M ⟶ M') (x : j.k.obj L' M' ⟶ V.softD) :
    j.upEv (j.k.map f g ≫ x) =
      j.k.map (l.up.map f) (c.up.map g) ≫ j.upEv x := by
  unfold Region.Joint.upEv
  rw [Functor.map_comp, up j]
end

omit [CostLinear ℝ C] in
lemma nailed : Nailed p (A.amp X) := fun _ _ _ => ⟨A.nailed_left .., A.nailed_right ..⟩

omit [CostLinear ℝ C] in
lemma bounded {Z : ℤ → PCat l.stage} {i}
    (h : RList.Bounded (fun n => (Z n).l i)) : RList.Bounded (fun n => (A.amp (Z n)).l i) := by
  obtain ⟨u,h⟩ := h
  exact ⟨u,fun n hn => ⟨fun j => (h n hn).false j.2⟩⟩

section
variable {b c : Region W} (j : l.Joint c b)

lemma co
    {L L' N : (l.pm false).Cat} {M M' O P P' Q : (c.pm false).Cat} {V : (b.pm false).Cat}
    {x : V ⟶ j.k.obj L M} {y : V ⟶ j.k.obj L' M'}
    {r : L ⟶ N} {s : L' ⟶ N} {t : M ⟶ O} {u : M' ⟶ O}
    {i : M ⟶ P} {k : M' ⟶ P'} {a : P ⟶ Q} {b' : P' ⟶ Q}
    (e : x ≫ j.k.map r t = y ≫ j.k.map s u)
    (v : O ⟶ Q)
    (ha : i ≫ a = t ≫ v) (hb : k ≫ b' = u ≫ v) :
    (x ≫ j.k.map (𝟙 _) i) ≫ j.k.map r a =
      (y ≫ j.k.map (𝟙 _) k) ≫ j.k.map s b' := by
  have e' := congrArg (· ≫ j.k.map (𝟙 N) v) e
  simpa only [Category.assoc, ← j.k.map_comp, Category.id_comp, Category.comp_id,
    ha, hb] using e'

lemma ev
    {L L' N P P' Q : (l.pm false).Cat} {M M' O : (c.pm false).Cat} {V : (b.pm false).Cat}
    {x : j.k.obj L M ⟶ V} {y : j.k.obj L' M' ⟶ V}
    {r : N ⟶ L} {s : N ⟶ L'} {t : O ⟶ M} {u : O ⟶ M'}
    {i : P ⟶ L} {k : P' ⟶ L'} {a : Q ⟶ P} {b' : Q ⟶ P'}
    (e : j.k.map r t ≫ x = j.k.map s u ≫ y)
    (v : Q ⟶ N)
    (ha : a ≫ i = v ≫ r) (hb : b' ≫ k = v ≫ s) :
    j.k.map a t ≫ j.k.map i (𝟙 _) ≫ x =
      j.k.map b' u ≫ j.k.map k (𝟙 _) ≫ y := by
  have e' := congrArg (j.k.map v (𝟙 O) ≫ ·) e
  simpa only [← Category.assoc, ← j.k.map_comp, Category.id_comp, Category.comp_id,
    ha, hb] using e'

end

variable {b c bl lc z : Region W}
  {h : b.Joint l bl} {j : l.Joint c lc}
  {V : bl.Vacuum Place.cost} {U : lc.Vacuum Place.cost}
  {B : CX b} {F : CX c} {g : Going B} {d : Going F}
  (T : Tie h j V U g d)

@[instance_reducible]
def bind : Tie h j V U g d where
  L n := A.amp (T.L n)
  thin n i := sigma_thin (fun _ => T.thin n i)
  back n := (A.change _).inv ≫ T.back n ≫ (A.change _).hom
  η n := T.η n ≫ h.k.map (𝟙 _) (A.change _).hom
  e n := j.k.map (A.change _).inv (𝟙 _) ≫ T.e n
  chain_η n := co h (T.chain_η n) (A.change _).hom (by simp) (by simp)
  chain_e n := ev j (T.chain_e n) (A.change _).inv (by simp) (by simp)
  adj_back n := by
    simp only [Functor.map_comp, Category.assoc, adjInv_assoc]
    rw [← Category.assoc (l.ι _), T.adj_back, Category.assoc, adjHom]
  adj_η n := by
    rw [upCo h, b.up.map_id]
    exact co h (T.adj_η n) _ (by rw [Category.comp_id, Category.id_comp]) (adjHom ..).symm
  adj_e n := by
    rw [upEv j, c.up.map_id]
    exact ev j (T.adj_e n) (A.change _).inv (adjInv ..) (by simp)
  square n := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (T.back _), T.square, Limits.zero_comp, Limits.comp_zero]
  bounded i := A.bounded (T.bounded i)
  warm_back n := ((T.warm_back n).post _).pre _
  warm_η n := (T.warm_η n).post _
  warm_e n := (T.warm_e n).pre _

lemma cross (r : bl.Joint c z) (s : b.Joint lc z) (n) :
    (A.bind T).cross r s n = T.cross r s n := by
  simp only [Tie.cross, bind]
  have eq := r.k.map_comp (T.η n) (h.k.map (𝟙 _) (A.change _).hom)
    (𝟙 (c.soft (F.X n))) (𝟙 _)
  rw [Category.id_comp] at eq
  rw [eq, Category.assoc, h.k.assoc_natural_assoc _ j.k s.k, ← s.k.map_comp,
    ← Category.assoc (j.k.map _ _), ← j.k.map_comp, Iso.hom_inv_id, Category.id_comp,
    Category.id_comp, j.k.map_id, Category.id_comp]

lemma snake {p₁ p₂ : Place → End W}
    (r : c.Adds V z p₁) (s : b.Adds U z p₂) (n) :
    (A.bind T).snake r s n = T.snake r s n := by
  unfold Tie.snake
  rw [cross A T _ _]

variable {R : Ray W}

def hum (a : R.On l X) : R.On l (A.amp X) :=
  (R.plain l).relabel (A.hard X) (A.hard X) a

lemma hum_hom (a : R.On l X) :
    R.Safe l a (A.hum X a) (A.change X).hom :=
  (R.embed l false).square ((R.plain l).square_relabel ..)

lemma hum_inv (a : R.On l X) :
    R.Safe l (A.hum X a) a (A.change X).inv := by
  rw [← IsIso.Iso.inv_hom]
  exact (A.hum_hom X a).inv

lemma quiet (a : R.On l X) : R.Safe l a a (𝟙 _) := Bimod.Square.id ..

lemma Safe_combo
    {X X' : PCat l.stage} {Y Y' : PCat c.stage}
    {x : R.On l X} {x' : R.On l X'} {y : R.On c Y} {y' : R.On c Y'}
    {f : l.soft X ⟶ l.soft X'} {g : c.soft Y ⟶ c.soft Y'}
    (hf : R.Safe l x x' f) (hg : R.Safe c y y' g) :
    R.Test lc false ((R.tensor j).edge x y) ((R.tensor j).edge x' y')
      ((j.staticSoft X Y).iso.hom ≫ j.k.map f g ≫ (j.staticSoft X' Y').iso.inv) :=
  Ray.Test.tensor j hf hg

variable {a : ∀ n, R.On b (B.X n)} {u : ∀ n, R.On c (F.X n)}
  {v : R.Wire V} {w : R.Wire U}

def signal (s : T.Signal R a u v w) : (A.bind T).Signal R a u v w where
  act n := A.hum _ (s.act n)
  co n := by
    have E := Bimod.Square.comp (s.co n) (Safe_combo (j := h) (quiet _ _) (A.hum_hom _ _))
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc] at E
    exact E
  ev n := by
    have E := Bimod.Square.comp (Safe_combo (j := j) (A.hum_inv _ _) (quiet _ _)) (s.ev n)
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc] at E
    exact E

end Gear.Ampli

/-! ## Positive terms -/

namespace Gear

variable {I : Type*} {b : PBase W I}

def Sparks (a : ℝ) (X Y : PCat b) : AddSubgroup (X ⟶ Y) where
  carrier := {f | ∃ g h : X ⟶ Y, g.Static ∧ Del a h ∧ g + h = f}
  zero_mem' := ⟨_,_,PCat.static_zero,.zero,zero_add _⟩
  add_mem' := by
    rintro _ _ ⟨_,_,u,v,rfl⟩ ⟨_,_,u',v',rfl⟩
    exact ⟨_,_,u.add u', v.add v',add_add_add_comm ..⟩
  neg_mem' := by
    rintro _ ⟨_,_,u,v,rfl⟩
    exact ⟨_,_,u.neg,v.neg,(neg_add ..).symm⟩

namespace Sparks

variable {X Y Z : PCat b} {a : ℝ} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma static (hf : f.Static) : f ∈ Sparks a X Y :=
  ⟨_,_,hf,.zero,add_zero _⟩

lemma delayed (hf : Del a f) : f ∈ Sparks a X Y :=
  ⟨_,_,PCat.static_zero,hf,zero_add _⟩

open Preadditive

lemma pre (hf : f.Static) (wf : Forward f) (hg : g ∈ Sparks a Y Z) :
    f ≫ g ∈ Sparks a X Z := by
  obtain ⟨_,_,u,v,rfl⟩ := hg
  exact ⟨_,_,hf.comp u,wf.del.zero_comp v,(comp_add ..).symm⟩

lemma post (hg : g.Static) (wg : Forward g) (hf : f ∈ Sparks a X Y) :
    f ≫ g ∈ Sparks a X Z := by
  obtain ⟨_,_,u,v,rfl⟩ := hf
  exact ⟨_,_,u.comp hg,v.comp_zero wg.del,(add_comp ..).symm⟩

lemma bright {c : PBase W Unit} {r} (hr : b.CanReindex c r)
    (ha : 0 < a) (hf : f ∈ Sparks a X Y) : Bright ((PCat.reindex hr).map f) := by
  obtain ⟨_,_,u,v,rfl⟩ := hf
  exact ⟨_,_,u.reindex _,⟨_,ha,v.map _⟩,(Functor.map_add ..).symm⟩

end Sparks

variable {J : Type} [Finite J] [Preorder J] {c : Cell J}
  {X : J ⥤ PCat b} {K : CochainComplex (PCat b) ℤ}

open Preadditive

lemma spark {x : c.Frame X K} (d : Driven x) (w : FixedLegs x) {a : ℝ}
    (h : ∀ {i j} (f : i ⟶ j), X.map f ∈ Sparks a _ _) (n) :
    K.d n (n+1) ∈ Sparks a _ _ := by
  let := Fintype.ofFinite J
  rw [← Category.id_comp (K.d ..), ← x.total, sum_comp]
  refine sum_mem fun i _ => ?_
  by_cases hi : c.deg i = n
  · rw [Category.assoc]
    apply Sparks.pre (w.π ..) (d.π ..)
    rw [← Category.comp_id (x.ι .. ≫ _), ← x.total, comp_sum]
    refine sum_mem fun j _ => ?_
    rw [← Category.assoc, Category.assoc (x.ι ..), x.matrix _ _ _ hi]
    apply Sparks.post (w.ι ..) (d.ι ..)
    rw [Cell.edge]
    split
    · exact zsmul_mem (h _) _
    · exact zero_mem _
  rw [x.π_zero hi, Limits.zero_comp, Limits.zero_comp]
  exact zero_mem _

namespace Ampli

variable {p : I → End W} (A : Ampli b p)

@[instance_reducible]
def boost : PCat b ⥤ PCat b where
  obj := A.amp
  map f := (A.iso _).inv ≫ f ≫ (A.iso _).hom
  map_id _ := by simp
  map_comp _ _ := by simp

instance : A.boost.Additive where
  map_add := by simp [boost, add_comp, comp_add]

instance : PreservesForward A.boost :=
  ⟨fun hf => (A.forward_inv _).comp (hf.comp (A.forward_hom _))⟩

lemma boost_static {M N : PCat b} {f : M ⟶ N} (hf : f.Static) :
    (A.boost.map f).Static :=
  (A.static_inv _).comp (hf.comp (A.static_hom _))

def vent (X : J ⥤ PCat b) : X ⋙ A.boost ≅ X :=
  NatIso.ofComponents (fun _ => (A.iso _).symm) (by
    intro _ _ _
    rw [Functor.comp_map]
    change ((_ ≫ _ ≫ _) ≫ (A.iso _).inv) = _
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl)

abbrev loud (K : CochainComplex (PCat b) ℤ) :=
  (A.boost.mapHomologicalComplex _).obj K

def frame (x : c.Frame X K) : c.Frame X (A.loud K) :=
  (x.map A.boost).change (A.vent X)

lemma driven {x : c.Frame X K} (d : Driven x) : Driven (A.frame x) :=
  (d.map A.boost).change (A.vent _) (fun _ => A.forward_inv _) (fun _ => A.forward_hom _)

lemma fixed {x : c.Frame X K} (w : FixedLegs x) : FixedLegs (A.frame x) where
  π _ _ := (A.boost_static (w.π ..)).comp (A.static_inv _)
  ι _ _ := (A.static_hom _).comp (A.boost_static (w.ι ..))

end Ampli

lemma hub_bounded (s : Finset ℝ) (X : Faces s ⥤ PCat b) (i : I) :
    RList.Bounded (fun n => ((hub (simplex s) X).X n).l i) := by
  refine ⟨s.card, fun n hn => ⟨fun j => hn ?_⟩⟩
  let t : Faces s := j.fst.val
  have e : (t.val.card : ℤ) = n := j.fst.property
  rw [← e]
  exact_mod_cast And.intro (Nat.zero_le _) (Finset.card_le_card t.property.1)

end Gear
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
