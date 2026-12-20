module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.ReadRule
public import OAI.AlgebraicGeometry.FunctionFieldBSD.WeakCompletion.WC

/-!
# The coordinate rings of intersections as chart rule data
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA

open _root_.AlgebraicGeometry CategoryTheory Limits

variable {T S : Type} [CommRing T] [CommRing S]
    {X Y : Scheme.{0}} {ι : Type}

variable (g : X ⟶ PSpace ι)

def chart (i : ι) : X.Opens := g ⁻¹ᵁ PSpace.chart i
def region (s : Finset ι) : X.Opens := QC.Cech.inter (chart g) s

lemma region_anti : Antitone (region g) := QC.Cech.anti_inter _

def Aff : Prop := ∀ s : Finset ι, s.Nonempty → IsAffineOpen (region g s)

abbrev O (s : Finset ι) := Γ(X, region g s)

variable {s u : Finset ι}

def res (e : s ⊆ u) : O g s →+* O g u :=
  (X.presheaf.map (homOfLE (region_anti g e)).op).hom

lemma res_id (s : Finset ι) : res g (le_refl s) = .id _ :=
  congrArg CommRingCat.Hom.hom (X.presheaf.map_id _)

lemma res_comp {v} (e : s ⊆ u) (d : u ⊆ v) :
    (res g d).comp (res g e) = res g (e.trans d) :=
  congrArg CommRingCat.Hom.hom (X.presheaf.map_comp _ _).symm

lemma on_iff (x : Sp T ⟶ X) (s) :
    On g x s ↔ ⊤ ≤ x ⁻¹ᵁ region g s :=
  ⟨fun h t _ => (QC.Cech.mem_inter _ (x := x t)).mpr (fun i a => h i a t),
    fun h i a t => (QC.Cech.mem_inter _ (x := x t)).mp (h trivial) i a⟩

def ev (x : Sp T ⟶ X) (s) (h : On g x s) : O g s →+* T :=
  (x.appLE _ _ ((on_iff _ _ _).mp h) ≫ (Scheme.ΓSpecIso _).hom).hom

variable {g}

lemma ev_res {x : Sp T ⟶ X} (e : s ⊆ u) (h : On g x u) (a : O g s) :
    ev g x u h (res g e a) = ev g x s (fun i b => h i (e b)) a :=
  ConcreteCategory.congr_hom (x.map_appLE_assoc _ _ _) _

lemma ev_nat {x : Sp T ⟶ X} {y : Sp S ⟶ X} {h : On g x s} {k : On g y s}
    (φ : T →+* S) (e : Sp.map φ ≫ x = y) (a) :
    φ (ev g x s h a) = ev g y s k a := by
  subst y
  change (x.appLE _ _ _ ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ) a = _
  rw [← Scheme.ΓSpecIso_naturality]
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_comp_appLE_assoc (Sp.map φ) x _ ⊤ ⊤ ((on_iff _ _ _).mp h)
      le_rfl (Scheme.ΓSpecIso _).hom) _

lemma ev_sp (aff : IsAffineOpen (region g s)) (x : Sp T ⟶ X) (h : On g x s) :
    Sp.map (ev g x s h) ≫ aff.fromSpec = x := by
  change Spec.map (x.appLE _ _ _ ≫ (Scheme.ΓSpecIso _).hom) ≫ _ = _
  rw [Spec.map_comp_assoc, aff.SpecMap_appLE_fromSpec x (isAffineOpen_top _),
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

lemma generic_on (aff : IsAffineOpen (region g s)) (φ : O g s →+* T) :
    On g (Sp.map φ ≫ aff.fromSpec) s := by
  rw [on_iff,Scheme.Hom.comp_preimage,aff.fromSpec_preimage_self]
  exact le_rfl

lemma generic_ev (aff : IsAffineOpen (region g s)) (φ : O g s →+* T) :
    ev g _ _ (generic_on aff φ) = φ := by
  have e := congrArg Sp.pre ((cancel_mono _).mp (ev_sp aff _ (generic_on aff φ)))
  rwa [Sp.pre_map,Sp.pre_map] at e

variable (g)

def algCube : AddCube ι where
  M s := O g s
  res e := (res g e).toAddMonoidHom
  id _ := RingHom.congr_fun (res_id _ _) _
  comp e d _ := RingHom.congr_fun (res_comp _ e d) _

variable {g}

def algRule (aff : Aff g) : ReadRule g alg (algCube g) where
  eval _ x s h := (ev g x s h).toAddMonoidHom
  nat := by intros; apply ev_nat <;> assumption
  res e h _ := ev_res e h _
  realize {s} hs r := by
    refine ⟨r.val (T := O g s) trivial _ (generic_on (aff s hs) (.id _)),
      fun t x h => r.nat (ev g x s h) ?_⟩
    rw [Sp.map_id,Category.id_comp,ev_sp]
  detect {s} hs {z w} hyp := by
    have e := hyp trivial _ (generic_on (aff s hs) (.id _))
    rw [generic_ev] at e
    exact e

open DaggerRing (unit)

variable (g) (p : ℕ)

def weakCube : AddCube ι where
  M s := DaggerRing p (O g s)
  res e := (DaggerRing.map p (res g e)).toAddMonoidHom
  id {s} x := by
    change DaggerRing.map p (res g _) x = _
    rw [res_id,DaggerRing.map_id]; rfl
  comp e d x := RingHom.congr_fun
    ((DaggerRing.map_comp p (res g e) (res g d)).symm.trans
      (congrArg (DaggerRing.map p) (res_comp g e d))) x

def unitMap : (algCube g).Hom (weakCube g p) where
  app s := (unit p (O g s)).toAddMonoidHom
  nat e x := DaggerRing.map_unit p (res g e) x

variable {g}

def weakRule (aff : Aff g) : ReadRule g (WC p) (weakCube g p) where
  eval t x s h := (t.lift (ev g x s h)).toAddMonoidHom
  nat := by
    intro T S _ _ t d x y s h k φ e z
    suffices eq : φ.comp (t.lift (ev g x s h)) = d.lift (ev g y s k) from RingHom.congr_fun eq z
    apply d.hom_ext
    intro
    rw [RingHom.comp_apply, WC.lift_unit,WC.lift_unit]
    exact ev_nat φ e _
  res := by
    intro T _ t x s u e h z
    suffices eq : (t.lift (ev g x u h)).comp (DaggerRing.map p (res g e)) =
        t.lift (ev g x s (fun i a => h i (e a))) from RingHom.congr_fun eq z
    apply t.hom_ext
    intro
    rw [RingHom.comp_apply,DaggerRing.map_unit,WC.lift_unit,WC.lift_unit]
    exact ev_res e h _
  realize {s} hs r := by
    refine ⟨r.val (T := DaggerRing p (O g s)) (DaggerRing.wc p _) _ (generic_on (aff s hs) (unit p _)),
      fun t x h => r.nat (t.lift (ev g x s h)) ?_⟩
    rw [← Sp.map_comp_assoc,WC.lift_comp_unit,ev_sp]
  detect {s} hs {z w} hyp := by
    have e := hyp (DaggerRing.wc p (O g s)) _ (generic_on (aff s hs) (unit p _))
    have id : (DaggerRing.wc p (O g s)).lift (unit p _) = .id _ :=
      (DaggerRing.wc p _).hom_ext fun _ => WC.lift_unit ..
    rw [generic_ev,id] at e
    exact e

lemma comparison [LinearOrder ι] [Fintype ι] (aff : Aff g) (h : (unitMap g p).box.ce.Acyclic) :
    Comparison p g :=
  ReadRule.comparison (algRule aff) (weakRule p aff) (unitMap g p) ((unitMap g p).qiso_of_acyclic h)
    (fun t x s a z => t.lift_unit (ev g x s a) z)

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.ChartGAGA
