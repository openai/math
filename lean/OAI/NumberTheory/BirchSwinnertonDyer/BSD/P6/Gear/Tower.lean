module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.GearBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Splitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Functor

/-!
# Intertwinement and persistence on gear
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
open BSD.P3.Stars BSD.SharedCat

namespace BSD.P6.Gear

variable {I G : Type} [LinearOrder I] [Group G]
  {p q : Aster I G → Prop}
  {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {X : Subtype p ⥤ C} {Y : Subtype q ⥤ D} {k : ℤ}
  {A B Ω : Sample p} {K L M : CochainComplex C ℤ}
  (a : Gear X A K) (b : Gear X B L) (c : Gear X Ω M)

abbrev tower (k : ℤ) (X : Subtype p ⥤ C) := Sample.tower 0 X ⋙ HPartial.of k

def node (k : ℤ) : (HPartial.of k).obj K ≅ (tower k X).obj A := (HPartial.of k).mapIso a.iso


def arrow (f : PMor k K L) : (tower k X).obj A ⟶ (tower k X).obj B :=
  (a.node k).inv ≫ f.classOf ≫ (b.node k).hom

lemma arrow_inj {f g : PMor k K L} :
    a.arrow b f = a.arrow b g ↔ f.classOf = g.classOf := by
  rw [arrow, arrow, cancel_epi, cancel_mono]

lemma arrow_comp (f : PMor k K L) (g : PMor k L M) :
    a.arrow c (f.comp g) = a.arrow b f ≫ b.arrow c g := by
  simp [arrow]

lemma arrow_res (s : A ⟶ B) :
    a.arrow b (PMor.ofHom k (a.res b s)) = (tower k X).map s := by
  let F := HPartial.of (C := C) k
  change F.map _ ≫ F.map (_ ≫ _ ≫ _) ≫ F.map _ = F.map _
  rw [← F.map_comp, ← F.map_comp]
  simp

def Fits (f : PMor k K L) := Intertwines (tower k X) (a.arrow b f)

def Local (f : PMor k K L) := LocalIntertwines (tower k X) (a.arrow b f)

def Stays (f : PMor k K L) := Persistent (tower k X) (a.arrow b f)

abbrev Split (k : ℤ) (X : Subtype p ⥤ C) (A : Sample p) :=
  Nonempty (Splitting (tower k X) A)

lemma local_res (s : A ⟶ B) : a.Local b (PMor.ofHom k (a.res b s)) := by
  rw [Local, arrow_res]
  exact LocalIntertwines.map _ s

section

variable {a b c}
  {f f' : PMor k K L} {g g' : PMor k L M}

lemma Local.fits (h : a.Local b f) : a.Fits b f :=
  LocalIntertwines.intertwines h

lemma Fits.comp [IsCodirectedOrder (Sample p)]
    (hf : a.Fits b f) (hg : b.Fits c g) :
    a.Fits c (f.comp g) := by
  rw [Fits, arrow_comp a b]
  exact Intertwines.comp hf hg

lemma Stays.agree (hf : a.Stays b f) (s : Split k X B)
    (hg : b.Fits c g) (hg' : b.Fits c g') :
    f.classOf ≫ g.classOf = f.classOf ≫ g'.classOf := by
  rw [← PMor.classOf_comp, ← PMor.classOf_comp, ← arrow_inj a c,
    arrow_comp a b, arrow_comp a b]
  exact s.some.agree hf hg hg'

lemma Stays.fixed (hf : a.Stays b f) {g : PMor k L L} (hg : b.Local b g) :
    f.classOf ≫ g.classOf = f.classOf := by
  rw [← PMor.classOf_comp, ← arrow_inj a b, arrow_comp a b]
  exact Persistent.fixed hf hg

lemma Fits.congr (h : a.Fits b f) (e : f.classOf = f'.classOf) :
    a.Fits b f' := by rwa [Fits, ← (arrow_inj a b).mpr e]

lemma Local.congr (h : a.Local b f) (e : f.classOf = f'.classOf) :
    a.Local b f' := by rwa [Local, ← (arrow_inj a b).mpr e]

lemma Stays.congr (h : a.Stays b f) (e : f.classOf = f'.classOf) :
    a.Stays b f' := by rwa [Stays, ← (arrow_inj a b).mpr e]

end

lemma witness_iff (f : PMor k K L) (u : Ω ⟶ A) (v : Ω ⟶ B) :
    (tower k X).map u ≫ a.arrow b f = (tower k X).map v ↔
      (HPartial.of k).map (c.res a u) ≫ f.classOf = (HPartial.of k).map (c.res b v) := by
  rw [← arrow_res c a, ← arrow_res c b, ← arrow_comp, arrow_inj]
  rfl

lemma factor_iff (f : PMor k K L) (v : Ω ⟶ B) :
    (∃ r, r ≫ (tower k X).map v = a.arrow b f) ↔
      ∃ r, r ≫ (HPartial.of k).map (c.res b v) = f.classOf := by
  rw [← arrow_res c b]
  let F := HPartial.of (C := C) k
  change (∃ r, r ≫ ((c.node k).inv ≫ F.map _ ≫ (b.node k).hom) =
    (a.node k).inv ≫ f.classOf ≫ (b.node k).hom) ↔ _
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨(a.node k).hom ≫ r ≫ (c.node k).inv, ?_⟩
    rw [← cancel_mono (b.node k).hom]
    simpa using (a.node k).hom ≫= hr
  · rintro ⟨r,hr⟩
    refine ⟨(a.node k).inv ≫ r ≫ (c.node k).hom, ?_⟩
    simp [← hr,F]

variable {h : p ≤ q} {U : C ⥤ D} [U.Additive]
  (s : Move h U X Y)

omit [HasFiniteBiproducts C] [HasFiniteBiproducts D] in
private lemma map_ofHom (g : K ⟶ L) :
    (HPartial.of k).map ((U.mapHomologicalComplex _).map g) =
    (HPartial.map U k).map ((HPartial.of k).map g) := by
  exact congrArg PMor.classOf (PMor.map_ofHom U k g).symm

lemma map_witness (f : PMor k K L) (u : Ω ⟶ A) (v : Ω ⟶ B)
    (e : (tower k X).map u ≫ a.arrow b f = (tower k X).map v) :
    (tower k Y).map ((Sample.enlarge h).map u) ≫
      (s.push a).arrow (s.push b) (f.map U) =
        (tower k Y).map ((Sample.enlarge h).map v) := by
  let c := canonical X Ω
  refine (witness_iff (s.push a) (s.push b) (s.push c) ..).mpr ?_
  erw [Move.push_res, Move.push_res, map_ofHom, map_ofHom, PMor.classOf_map,
       ← (HPartial.map U k).map_comp, (witness_iff a b c f u v).mp e]

variable {a b} {f : PMor k K L}

lemma Fits.map (e : a.Fits b f) : (s.push a).Fits (s.push b) (f.map U) := by
  obtain ⟨w,u,v,e⟩ := e
  exact ⟨_, _, _, map_witness a b s f u v e⟩

lemma Local.map (e : a.Local b f) : (s.push a).Local (s.push b) (f.map U) := by
  obtain ⟨w,u,v,e,h⟩ := e
  exact ⟨_, _, _, map_witness a b s f u v e, h⟩

lemma Stays.map (e : a.Stays b f)
    (full : ∀ z, q z → z.face ⊆ B.block → p z) :
    (s.push a).Stays (s.push b) (f.map U) := by
  intro w v hw
  let w' : Sample p :=
    ⟨w.block, w.test.1, fun i => full _ (w.test.2 i) (by
      rw [w.test.1.face]; exact i.2.1.trans hw)⟩
  let v' : w' ⟶ B := homOfLE (Sample.ofArrow
    ⟨(Sample.arrow v.le).sub, (Sample.arrow v.le).le⟩)
  let c := canonical X w'
  refine (factor_iff (s.push a) (s.push b) (s.push c) _ ((Sample.enlarge h).map v')).mpr ?_
  obtain ⟨r,hr⟩ := (factor_iff a b c f v').mp (e w' v' hw)
  refine ⟨(HPartial.map U k).map r, ?_⟩
  erw [Move.push_res, map_ofHom, PMor.classOf_map, ← (HPartial.map U k).map_comp, hr]

section

variable {K' L' : CochainComplex C ℤ} (a' : Gear X A K') (b' : Gear X B L') (g : PMor k K' L')

lemma arrow_eq
    (e : f.classOf ≫ (HPartial.of k).map (b.align b').hom =
      (HPartial.of k).map (a.align a').hom ≫ g.classOf) :
    a.arrow b f = a'.arrow b' g := by
  have q : a.arrow b' (f.comp (PMor.ofHom k (b.res b' (𝟙 _)))) =
      a.arrow b' ((PMor.ofHom k (a.res a' (𝟙 _))).comp g) :=
    (a.arrow_inj b').mpr (by rw [res_refl, res_refl]; exact e)
  rw [arrow_comp a b, arrow_comp a a', arrow_res, arrow_res] at q
  rwa [(tower k X).map_id, (tower k X).map_id, Category.comp_id, Category.id_comp] at q

lemma arrow_eq_of_eq
    (e : ∀ n, f.f n ≫ (b.align b').hom.f n = (a.align a').hom.f n ≫ g.f n) :
    a.arrow b f = a'.arrow b' g := by
  apply arrow_eq
  exact congrArg PMor.classOf
    (show f.comp (PMor.ofHom k _) = (PMor.ofHom k _).comp g from
      PMor.f_ext (fun i => by simpa using e i))

end

end BSD.P6.Gear

end OAI.NumberTheory.BirchSwinnertonDyer
