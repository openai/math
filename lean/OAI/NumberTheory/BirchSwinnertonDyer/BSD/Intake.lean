module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Resolutions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Triad.TriadExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SplitSquare
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpinShape
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.MapTame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Resolution
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame

/-!
# Transporting resolutions

Here we gather an exact functor recipe (`Ribbon.Basecamp.Intake`)
and some categorical facts used with it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open _root_.CategoryTheory CategoryTheory Limits Preadditive SharedCat

namespace SharedCat

variable {C : Type*} [Category* C] [Preadditive C]
    {K X R K' L M : C}

/-- Comparison of split exact lines with isomorphic kernels
gives a split right square. -/
theorem splitSquare_of_kernel {k : K ⟶ X} {g : X ⟶ R} (top : AbsSES k g)
    {l : K' ⟶ L} {p : L ⟶ M} (bottom : AbsSES l p)
    (e : K ≅ K')
    {f : X ⟶ L} {q : R ⟶ M}
    (left : k ≫ f = e.hom ≫ l) (right : f ≫ p = g ≫ q) :
    Nonempty (SplitSquare f g p q) := by
  obtain ⟨⟨r,s,kr,sg,t⟩⟩ := top.nonempty_splitting
  obtain ⟨⟨r',s',lr,sp,t'⟩⟩ := bottom.nonempty_splitting
  dsimp at r s kr sg t r' s' lr sp t'
  let a := r' ≫ e.inv ≫ k
  have af : a ≫ f = 𝟙 _ - p ≫ s' := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc,left,Iso.inv_hom_id_assoc]
    exact eq_sub_of_add_eq t'
  have ag : a ≫ g = 0 := by simp [a,top.zero]
  refine ⟨⟨right,s',sp,a,s - s ≫ f ≫ a,af,ag,?_,?_,?_⟩⟩
  · rw [sub_comp, Category.assoc,Category.assoc,af, comp_sub, Category.comp_id, comp_sub,
      sub_sub_cancel, ← Category.assoc f, right, Category.assoc,
      ← Category.assoc s, sg, Category.id_comp]
  · simp [sg,ag]
  · rw [comp_sub, add_comm, sub_add_eq_add_sub, add_sub_assoc]
    have e₁ : k ≫ f ≫ a = k := by
      dsimp only [a]
      rw [← Category.assoc, left, Category.assoc, ← Category.assoc l,lr,
        Category.id_comp, Iso.hom_inv_id_assoc]
    have e₂ := congrArg (fun h : X ⟶ X => h ≫ f ≫ a) t
    rw [add_comp, Category.assoc, Category.assoc, e₁, Category.id_comp] at e₂
    rw [← eq_sub_of_add_eq e₂, add_comm,t]

end SharedCat

namespace P4.Triad

variable {ι : Type*} [DecidableEq ι] {J : Finset ι}
    {C : Type*} [Category* C] [Preadditive C]

lemma primal_split (X : Triad J ⥤ C)
    (h : ∀ ⦃i a b c⦄ (l : Line i a b c),
      AbsSES (X.map (homOfLE l.fst)) (X.map (homOfLE l.snd)))
    {r t : Corner J} (le : r ≤ t) :
    IsSplitEpi (X.map (homOfLE (primal_mono le))) := by
  rcases t with ⟨t,ht⟩
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases le.eq_or_lt with rfl|lt
    · rw [show homOfLE (primal_mono le) = 𝟙 _ from rfl, X.map_id]
      infer_instance
    obtain ⟨i,m,n⟩ := Finset.exists_of_ssubset (show r.val ⊂ t from lt)
    let s : Corner J := ⟨t.erase i, (Finset.erase_subset ..).trans ht⟩
    have rs : r ≤ s := fun _ mr => Finset.mem_erase.mpr ⟨fun e => n (e ▸ mr), le mr⟩
    let a : Triad J :=
      ⟨{i}, t.erase i, by simpa using ht m, s.property, by simp⟩
    have l : Line i a (primal s) (primal ⟨t,ht⟩) :=
      ⟨rfl,(Finset.insert_erase m).symm,rfl,rfl⟩
    have : IsSplitEpi (X.map (homOfLE (primal_mono rs))) :=
      ih _ (Finset.erase_ssubset m) s.property rs
    have : IsSplitEpi (X.map (homOfLE l.snd)) :=
      .mk' ⟨_, (h l).splitting.s_g⟩
    rw [show homOfLE (primal_mono le) = homOfLE (primal_mono rs) ≫ homOfLE l.snd from rfl,
      X.map_comp]
    infer_instance

end P4.Triad

namespace P4.Ribbon.Basecamp

open Wide

variable {I : Type}

/-- Thresholds in range of the intake. -/
structure Range {C : Context} (u : I → ℝ) (s : I → Set ℝ) (lo hi : I → ℝ)
    (K : Caster C I) : Prop extends Fine u s K where
  lower (i) : lo i ≤ (K.wide i).floor
  upper (i) : (K.wide i).ceil ≤ hi i
  order (i) : (K.wide i).floor ≤ (K.wide i).ceil

lemma Travels.comp {C : Context} {u : I → ℝ} {s : I → Set ℝ} {X Z : Caster C I}
    {Y : I → Wide (Place ℚ) (Log.Raw C.R.A)}
    {f : ∀ i, X.wide i ⟶ Y i} {g : ∀ i, Y i ⟶ Z.wide i}
    (hf : Travels C u s f) (hg : Travels C u s g)
    (hX : Fine u s X) (hZ : Fine u s Z) :
    Travels C u s (fun i => f i ≫ g i) where
  tame := hf.tame.comp hg.tame hX.tame hZ.tame (.one ..) (.one ..) hf.fits hg.fits
  over i := (hf.over i).comp (hg.over i) (hX.over i) (hZ.over i)
  fits i := by simpa using (hf.fits i).comp (hg.fits i)

/-- An exact functor on supported tame framed families
in a particular range of thresholds. Only handles maps of fee one. -/
structure Intake (C : Context) (u : I → ℝ) (s : I → Set ℝ) (lo hi : I → ℝ)
    (D : Type*) [Category* D] [Preadditive D] where
  obj {X : Caster C I} (hx : Range u s lo hi X) : D
  map {X Y : Caster C I} (hx : Range u s lo hi X) (hy : Range u s lo hi Y)
    {f : ∀ i, X.wide i ⟶ Y.wide i} (hf : Travels C u s f) : obj hx ⟶ obj hy
  id {X : Caster C I} (hx : Range u s lo hi X)
    (hf : Travels C u s (fun i => 𝟙 (X.wide i))) :
      map hx hx hf = 𝟙 _
  comp {X Y Z : Caster C I} (hx : Range u s lo hi X) (hy : Range u s lo hi Y)
    (hz : Range u s lo hi Z)
    {f : ∀ i, X.wide i ⟶ Y.wide i} {g : ∀ i, Y.wide i ⟶ Z.wide i}
    (hf : Travels C u s f) (hg : Travels C u s g) :
      map hx hy hf ≫ map hy hz hg = map hx hz (hf.comp hg hx.toFine hz.toFine)
  bond {X Y Z : Caster C I} (hx : Range u s lo hi X) (hy : Range u s lo hi Y)
    (hz : Range u s lo hi Z)
    {f : ∀ i, X.wide i ⟶ Y.wide i} {g : ∀ i, Y.wide i ⟶ Z.wide i}
    (hf : Travels C u s f) (hg : Travels C u s g)
    (b : Bond C u s f g) :
      AbsSES (map hx hy hf) (map hy hz hg)

variable {C : Context} {u : I → ℝ} {s : I → Set ℝ} {lo hi : I → ℝ}
  {D : Type*} [Category* D] [Preadditive D]

namespace Intake

variable (A : Intake C u s lo hi D)

/-- Sends a cheap iso to an iso even if the inverse is only known
to fit with guard fee `g`. -/
def Sheds (g : I → Pole (Place ℚ)) : Prop :=
  ∀ ⦃X Y : Caster C I⦄ (hx : Range u s lo hi X) (hy : Range u s lo hi Y)
    (e : ∀ i, X.wide i ≅ Y.wide i)
    (hom : Travels C u s (fun i => (e i).hom))
    (_inv : Travels C u s (fun i => (e i).inv) (fun i => Fee.shift (g i))),
      IsIso (A.map hx hy hom)

variable {X Y Z : Caster C I}
    (hx : Range u s lo hi X) (hy : Range u s lo hi Y) (hz : Range u s lo hi Z)

lemma congr {f g : ∀ i, X.wide i ⟶ Y.wide i}
    (hf : Travels C u s f) (hg : Travels C u s g)
    (eq : ∀ i, f i = g i) :
    A.map hx hy hf = A.map hx hy hg := by
  obtain rfl := funext eq; rfl

lemma id' {f : ∀ i, X.wide i ⟶ X.wide i}
    (hf : Travels C u s f) (eq : ∀ i, f i = 𝟙 _) :
    A.map hx hx hf = 𝟙 _ := by
  obtain rfl := funext eq
  exact A.id hx hf

end Intake
end P4.Ribbon.Basecamp

namespace P4.Ribbon

open Basecamp

variable {I : Type}

lemma Trim.toRestrict {X Y : Ribbon} {axes} (h : Trim X Y axes) : Restrict X Y :=
  ⟨h.le,h.root,h.coeff,h.base.le⟩

/-- Controlling thresholds. -/
structure Altitude (C : Context) (lo hi : I → ℝ) (X : I → Ribbon) : Prop where
  lower (i) : lo i ≤ (X i).floor C
  upper (i) : (X i).ceil C ≤ hi i

/-- Ribbon family available to an intake. -/
structure Site (C : Context) (u : I → ℝ) (s : I → Set ℝ) (lo hi : I → ℝ)
    (X : I → Ribbon) : Prop extends Camp C u s X, Altitude C lo hi X

variable {C : Context} {u : I → ℝ} {s : I → Set ℝ} {lo hi : I → ℝ}

namespace Camp

variable {X Y : I → Ribbon} (hx : Camp C u s X) (hy : Camp C u s Y)

include hx

lemma fine : Fine u s (caster C X) :=
  ⟨hx.toCtrl.frame_tame,fun i => (hx.valid i).frame_over.mono (C.inBlock_mono (hx.within i))⟩

include hy

lemma link (h : ∀ i, Restrict (X i) (Y i)) (i) : Link C (X i) (Y i) :=
  (h i).link (hx.valid i) (hy.valid i)

lemma travels (h : ∀ i, Restrict (X i) (Y i)) :
    Travels C u s (fun i => res C (X i) (Y i)) where
  tame := hx.toCtrl.switch_tame hy.toCtrl (fun i => (h i).switch)
  over i := ((h i).over (hx.valid i) (hy.valid i)).mono
    (C.inBlock_mono (Set.union_subset (hx.within i) (hy.within i)))
  fits i := (h i).fits (hx.valid i) (hy.valid i)

end Camp

lemma Site.range {X} (hx : Site C u s lo hi X) :
    Range u s lo hi (caster C X) :=
  ⟨hx.toCamp.fine,hx.lower,hx.upper,fun _ => floor_le_ceil ..⟩

namespace Basecamp.Intake

variable {D : Type*} [Category* D] [Preadditive D]
    (A : Intake C u s lo hi D)

section

variable {X Y Z : I → Ribbon}
  (hx : Site C u s lo hi X) (hy : Site C u s lo hi Y)
  (hz : Site C u s lo hi Z)

abbrev read : D := A.obj hx.range

abbrev route (h : ∀ i, Restrict (X i) (Y i)) :
    A.read hx ⟶ A.read hy :=
  A.map hx.range hy.range (hx.toCamp.travels hy.toCamp h)

lemma route_id (h : ∀ i, Restrict (X i) (X i)) : A.route hx hx h = 𝟙 _ :=
  A.id' hx.range _ (fun i => res_self (hx.valid i))

lemma route_comp (h : ∀ i, Restrict (X i) (Y i)) (k : ∀ i, Restrict (Y i) (Z i))
    (l : ∀ i, Restrict (X i) (Z i)) :
    A.route hx hy h ≫ A.route hy hz k = A.route hx hz l :=
  (A.comp ..).trans (A.congr _ _ _ _
    (fun i => (hx.toCamp.link hy.toCamp h i).comp (hy.toCamp.link hz.toCamp k i)))

end

end Basecamp.Intake

/-- Thresholds for the interval vertex. -/
lemma interval_range {K : Caster C I} (h : Fine u s K)
    {d : I → Dart}
    (ceil : ∀ i, (K.wide i).ceil = ((d i).data C).ceil)
    (floor : ∀ i, (K.wide i).floor = ((d i).data C).floor)
    {b : I → ℝ}
    (hX : Altitude C (lo + b) (hi - b) (fun i => (d i).X))
    (hY : Altitude C (lo + b) (hi - b) (fun i => (d i).Y))
    (fee : ∀ i, (d i).surcharge ≤ b i) :
    Range u s lo hi K where
  toFine := h
  lower i := by
    rw [floor]
    exact le_sub_iff_add_le.mpr ((add_le_add le_rfl (fee i)).trans
      (le_min (hX.lower i) (hY.lower i)))
  upper i := by
    rw [ceil]
    exact (add_le_add le_rfl (fee i)).trans
      (le_sub_iff_add_le.mp (max_le (hX.upper i) (hY.upper i)))
  order i := by
    rw [floor,ceil]
    have n := (d i).surcharge_nonneg
    exact (((sub_le_self _ n).trans (min_le_left ..)).trans
      ((d i).X.floor_le_ceil C)).trans ((le_max_left ..).trans (le_add_of_nonneg_right n))

lemma Altitude.relax {X : I → Ribbon} {b : I → ℝ} (h : Altitude C (lo + b) (hi - b) X)
    (n : ∀ i, 0 ≤ b i) :
    Altitude C lo hi X :=
  ⟨fun i => (le_add_of_nonneg_right (n i)).trans (h.lower i),
    fun i => (h.upper i).trans (sub_le_self _ (n i))⟩

variable {D : Type*} [Category* D] [Preadditive D]
    (A : Intake C u s lo hi D)

section Cube
variable {ι : Type} {J : Finset ι}

/-- Summit with threshold budget, including activation
(`Ribbon.activation`). -/
structure Peak (C : Context) (u : I → ℝ) (s : I → Set ℝ) (lo hi : I → ℝ)
    (X : I → Corners J → Ribbon) (f : I → ι → ℝ) : Prop extends Summit C u s X f where
  altitude (t : Corners J) :
    Altitude C (lo + fun i => activation (X i)) (hi - fun i => activation (X i))
      (fun i => X i t)

namespace Peak

variable {X : I → Corners J → Ribbon} {f : I → ι → ℝ}

lemma of_squeeze (b : Basecamp s) (p : ∀ t, Site C u s lo hi (fun i => X i t))
    (h : ∀ i, Squeeze (X i) (f i)) : Peak C u s lo hi X f where
  toSummit := Summit.of_squeeze b (fun t => (p t).toCamp) h
  altitude t := by
    rw [show (fun i => activation (X i)) = 0 from funext fun i => (h i).activation,
      add_zero,sub_zero]
    exact (p t).toAltitude

variable (h : Peak C u s lo hi X f)

include h in
lemma site (t) : Site C u s lo hi (fun i => X i t) :=
  ⟨h.camp t,(h.altitude t).relax (fun i => activation_nonneg (X i))⟩

include h in
lemma step {a b : Corners J} (le : a ≤ b) (i : I) : Restrict (X i a) (X i b) :=
  ((h.positive i).trim _ _ le).toRestrict

@[instance_reducible]
def cube : Corners J ⥤ D where
  obj t := A.read (h.site t)
  map {r t} g := A.route (h.site r) (h.site t) (h.step (leOfHom g))
  map_id _ := A.route_id ..
  map_comp _ _ := (A.route_comp ..).symm

lemma cube_map {a b : Corners J} (g : a ⟶ b) :
    (h.cube A).map g = A.route (h.site a) (h.site b) (h.step (leOfHom g)) := rfl

include h in
lemma range [DecidableEq ι] (r : Resolution C u s X f) (t : Triad J) :
    Range u s lo hi (r.caster t) := by
  exact interval_range (d := fun i => dart (X i) (f i) t)
    (r.fine t) (r.ceil t) (r.floor t)
    (h.altitude t.base) (h.altitude t.endpt)
    (fun i => (h.positive i).surcharge_le t)

lemma extended [DecidableEq ι] :
    ∃ G : Triad J ⥤ D, Triad.primal_mono.functor ⋙ G = h.cube A ∧
      ∀ ⦃i a b c⦄ (l : Triad.Line i a b c),
        AbsSES (G.map (homOfLE l.fst)) (G.map (homOfLE l.snd)) := by
  obtain ⟨r⟩ := h.toSummit.resolve
  let G : Triad J ⥤ D := {
    obj t := A.obj (h.range r t)
    map g := A.map (h.range r _) (h.range r _) (r.travels (leOfHom g))
    map_id t := A.id' _ _ (r.id t)
    map_comp g k := ((A.comp ..).trans (A.congr _ _ _ _ (r.comp (leOfHom g) (leOfHom k)))).symm
  }
  refine ⟨G,CategoryTheory.Functor.hext (fun _ => rfl) ?_,?_⟩
  · intro a b g
    exact heq_of_eq (A.congr (h.range r (Triad.primal a)) (h.range r (Triad.primal b))
      (r.travels _) ((h.site a).toCamp.travels (h.site b).toCamp (h.step (leOfHom g)))
      (r.primal (leOfHom g)))
  · exact fun _ _ _ _ l => A.bond _ _ _ _ _ (r.bond l)

theorem exact [LinearOrder ι] [HasFiniteBiproducts D] (n : ℤ) (hn : 0 < n) :
    AbsoluteExactAt ((cubeFr J).cochain (h.cube A)) n := by
  obtain ⟨G,e,p⟩ := h.extended A
  rw [← e]
  exact Triad.primal_absolute G p n hn

theorem split {r t : Corners J} (g : r ⟶ t) :
    IsSplitEpi ((h.cube A).map g) := by
  classical
  obtain ⟨G,e,p⟩ := h.extended A
  rw [← e]
  exact Triad.primal_split G p (leOfHom g)

end Peak
end Cube

lemma KerLine.range {X Y : I → Ribbon} {x : I → ℝ}
    (r : KerLine C u s X Y x)
    (hx : Altitude C lo hi X) (hy : Altitude C lo hi Y)
    (sub : ∀ i, (Y i).leaves ⊆ (X i).leaves) :
    Range u s lo hi r.K :=
  interval_range (b := 0) r.fine r.ceil r.floor
    (by simpa only [add_zero,sub_zero]) (by simpa only [add_zero,sub_zero])
    (fun i => (Dart.surcharge_eq_zero _ (sub i)).le)

theorem Valley.split {X L R M : I → Ribbon} {x : I → ℝ}
    {g : I → Wide.Pole (Place ℚ)}
    (h : Valley C u s X L R M x g)
    (shed : A.Sheds g)
    (hx : Site C u s lo hi X) (hl : Site C u s lo hi L)
    (hr : Site C u s lo hi R) (hm : Site C u s lo hi M) :
    Nonempty (SplitSquare
      (A.route hx hl (fun i => (h.fenced i).xl.toRestrict))
      (A.route hx hr (fun i => (h.fenced i).xr.toRestrict))
      (A.route hl hm (fun i => (h.fenced i).lm.toRestrict))
      (A.route hr hm (fun i => (h.fenced i).rm.toRestrict))) := by
  obtain ⟨r⟩ := h.bridge
  have ks := r.src.range hx.toAltitude hr.toAltitude
    (fun i => (h.fenced i).xr.same_leaves (h.fenced i).leaf)
  have kt := r.tgt.range hl.toAltitude hm.toAltitude
    (fun i => (h.fenced i).lm.same_leaves ((h.fenced i).xl.subset (h.fenced i).leaf))
  have := shed ks kt r.iso r.travels r.inverse
  refine splitSquare_of_kernel
    (A.bond ks hx.range hr.range r.src.travels _ r.src.bond)
    (A.bond kt hl.range hm.range r.tgt.travels _ r.tgt.bond)
    (asIso (A.map ks kt r.travels)) ?_ ?_
  · erw [A.comp, A.comp]
    exact A.congr _ _ _ _ r.square
  · have xm i := (h.fenced i).xl.toRestrict.trans (h.fenced i).lm.toRestrict
    exact (A.route_comp hx hl hm _ (fun i => (h.fenced i).lm.toRestrict) xm).trans
      (A.route_comp hx hr hm (fun i => (h.fenced i).xr.toRestrict) _ xm).symm

end P4.Ribbon
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
