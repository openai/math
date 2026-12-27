module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP

/-!
# Change of abelian base through Pro, IP, PIP

A `Tunnel C D` extends an exact functor all the way through the tower. It has exact
functors at four levels `base`, `pro`, `ip`, `pip` and comparison isos for embeddings.
We use arbitrary such extensions with the preservation properties of the standard
extension. Thus composition of tunnels gives literal composition of functors, so
we needn't thread pseudofunctor comparisons through e.g. the spine.

`Tunnel.Hom` similarly extends a natural transformation; all higher levels are
uniquely determined by base.

API:
* `t : Tunnel C D`, `t.base`, `t.pro`, `t.ip`, `t.pip`
* squares `t.basePro`, `t.proIP`, `t.ipPIP`, `t.baseIP`, `t.proPIP`, `t.basePIP`
  (a `SqIso` with `.app X`, `.naturality`, `.iso`)
* `id`, `comp`, `std F` ; e.g. for composition square formula use
  `rw [comp_baseIP, SqIso.v_app]` (may need transparency adjustments)
* `f : t ⟶ u`; `f.base`, etc.; `f.basePro.w`, etc. express compatibility
  with squares.
* `liftHom t u`, `liftIso t u` lift natural transformations/isos;
  `stdHom` to use projections via `mapNatTrans` definitionally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat

universe v
variable (C D : Type*) [Category.{v} C] [Category.{v} D]

structure Tunnel where
  base : C ⥤ D
  pro : Pro C ⥤ Pro D
  ip : IP C ⥤ IP D
  pip : PIP C ⥤ PIP D
  basePro : SqIso Pro.const Pro.const base pro
  proIP : SqIso Ind.yoneda Ind.yoneda pro ip
  ipPIP : SqIso Pro.const Pro.const ip pip
  [base_lim : PreservesFiniteLimits base]
  [base_colim : PreservesFiniteColimits base]
  [pro_lim : PreservesLimits pro]
  [pro_colim : PreservesFiniteColimits pro]
  [ip_lim : PreservesFiniteLimits ip]
  [ip_colim : PreservesColimits ip]
  [pip_lim : PreservesLimits pip]
  [pip_colim : PreservesFiniteColimits pip]

namespace Tunnel
attribute [instance] base_lim base_colim
attribute [instance] pro_lim pro_colim
attribute [instance] ip_lim ip_colim
attribute [instance] pip_lim pip_colim

variable {C D} {E : Type*} [Category.{v} E]

def baseIP (t : Tunnel C D) : SqIso IP.const IP.const t.base t.ip :=
  SqIso.h t.basePro t.proIP

def basePIP (t : Tunnel C D) : SqIso PIP.const PIP.const t.base t.pip :=
  SqIso.h t.baseIP t.ipPIP

def proPIP (t : Tunnel C D) : SqIso PIP.ofPro PIP.ofPro t.pro t.pip :=
  SqIso.h t.proIP t.ipPIP

instance (priority := 50) (t : Tunnel C D) : PreservesLimitsOfSize.{0, 0} t.pro :=
  preservesLimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) (t : Tunnel C D) : PreservesColimitsOfSize.{0, 0} t.ip :=
  preservesColimitsOfSize_shrink.{0, v, 0, v} _

instance (priority := 50) (t : Tunnel C D) : PreservesLimitsOfSize.{0, 0} t.pip :=
  preservesLimitsOfSize_shrink.{0, v, 0, v} _

section Abelian
variable [Abelian C] [Abelian D]

instance (t : Tunnel C D) : t.base.Additive :=
  Functor.additive_of_preserves_binary_products _

instance (t : Tunnel C D) : t.pro.Additive :=
  Functor.additive_of_preserves_binary_products _

instance (t : Tunnel C D) : t.ip.Additive :=
  Functor.additive_of_preserves_binary_products _

instance (t : Tunnel C D) : t.pip.Additive :=
  Functor.additive_of_preserves_binary_products _

def std (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Tunnel C D where
  base := F
  pro := Pro.map F
  ip := IP.map F
  pip := PIP.map F
  basePro := ⟨Pro.constCompMapIso F⟩
  proIP := ⟨Ind.yonedaCompMapIso _⟩
  ipPIP := ⟨Pro.constCompMapIso _⟩

end Abelian

def id (C : Type*) [Category.{v} C] : Tunnel C C where
  base := 𝟭 _
  pro := 𝟭 _
  ip := 𝟭 _
  pip := 𝟭 _
  basePro := SqIso.id Pro.const
  proIP := SqIso.id Ind.yoneda
  ipPIP := SqIso.id Pro.const

def comp (t : Tunnel C D) (s : Tunnel D E) : Tunnel C E where
  base := t.base ⋙ s.base
  pro := t.pro ⋙ s.pro
  ip := t.ip ⋙ s.ip
  pip := t.pip ⋙ s.pip
  basePro := SqIso.v t.basePro s.basePro
  proIP := SqIso.v t.proIP s.proIP
  ipPIP := SqIso.v t.ipPIP s.ipPIP

set_option backward.isDefEq.respectTransparency false

lemma id_basePro (C : Type*) [Category.{v} C] :
    (id C).basePro = SqIso.id Pro.const := rfl

lemma id_proIP (C : Type*) [Category.{v} C] :
    (id C).proIP = SqIso.id Ind.yoneda := rfl

lemma id_ipPIP (C : Type*) [Category.{v} C] :
    (id C).ipPIP = SqIso.id Pro.const := rfl

lemma id_baseIP (C : Type*) [Category.{v} C] :
    (id C).baseIP = SqIso.id IP.const := by
  unfold baseIP
  rw [id_basePro, id_proIP]
  exact SqIso.h_id _ _

lemma id_basePIP (C : Type*) [Category.{v} C] :
    (id C).basePIP = SqIso.id PIP.const := by
  unfold basePIP
  rw [id_baseIP, id_ipPIP]
  exact SqIso.h_id _ _

lemma id_proPIP (C : Type*) [Category.{v} C] :
    (id C).proPIP = SqIso.id PIP.ofPro := by
  unfold proPIP
  rw [id_proIP, id_ipPIP]
  exact SqIso.h_id _ _

variable (t : Tunnel C D) (s : Tunnel D E)

lemma comp_basePro :
    (t.comp s).basePro = t.basePro.v s.basePro := rfl

lemma comp_proIP :
    (t.comp s).proIP = t.proIP.v s.proIP := rfl

lemma comp_ipPIP :
    (t.comp s).ipPIP = t.ipPIP.v s.ipPIP := rfl

lemma comp_baseIP :
    (t.comp s).baseIP = t.baseIP.v s.baseIP := by
  unfold baseIP
  rw [comp_basePro, comp_proIP]
  exact SqIso.interchange ..

lemma comp_basePIP :
    (t.comp s).basePIP = t.basePIP.v s.basePIP := by
  unfold basePIP
  rw [comp_baseIP, comp_ipPIP]
  exact SqIso.interchange ..

lemma comp_proPIP :
    (t.comp s).proPIP = t.proPIP.v s.proPIP := by
  unfold proPIP
  rw [comp_proIP, comp_ipPIP]
  exact SqIso.interchange ..

structure Hom (t u : Tunnel C D) where
  base : t.base ⟶ u.base
  pro : t.pro ⟶ u.pro
  ip : t.ip ⟶ u.ip
  pip : t.pip ⟶ u.pip
  basePro : t.basePro.Compatible u.basePro base pro
  proIP : t.proIP.Compatible u.proIP pro ip
  ipPIP : t.ipPIP.Compatible u.ipPIP ip pip

namespace Hom

variable {t} {u v : Tunnel C D}

lemma baseIP (f : t.Hom u) : t.baseIP.Compatible u.baseIP f.base f.ip :=
  f.basePro.h f.proIP

lemma basePIP (f : t.Hom u) : t.basePIP.Compatible u.basePIP f.base f.pip :=
  f.baseIP.h f.ipPIP

lemma proPIP (f : t.Hom u) : t.proPIP.Compatible u.proPIP f.pro f.pip :=
  f.proIP.h f.ipPIP

@[ext (iff := false)]
lemma ext {f g : t.Hom u} (h : f.base = g.base) : f = g := by
  have h : f.pro = g.pro := Pro.natTrans_ext (f.basePro.eq_of_eq g.basePro h)
  have h : f.ip = g.ip := Ind.natTrans_ext (f.proIP.eq_of_eq g.proIP h)
  have h : f.pip = g.pip := Pro.natTrans_ext (f.ipPIP.eq_of_eq g.ipPIP h)
  cases f
  cases g
  congr 1

def id (t : Tunnel C D) : t.Hom t where
  base := 𝟙 t.base
  pro := 𝟙 t.pro
  ip := 𝟙 t.ip
  pip := 𝟙 t.pip
  basePro := SqIso.compatible_id _
  proIP := SqIso.compatible_id _
  ipPIP := SqIso.compatible_id _

def comp (f : t.Hom u) (g : u.Hom v) : t.Hom v where
  base := f.base ≫ g.base
  pro := f.pro ≫ g.pro
  ip := f.ip ≫ g.ip
  pip := f.pip ≫ g.pip
  basePro := f.basePro.comp g.basePro
  proIP := f.proIP.comp g.proIP
  ipPIP := f.ipPIP.comp g.ipPIP

def whiskerRight (f : t.Hom u) (s : Tunnel D E) : (t.comp s).Hom (u.comp s) where
  base := Functor.whiskerRight f.base s.base
  pro := Functor.whiskerRight f.pro s.pro
  ip := Functor.whiskerRight f.ip s.ip
  pip := Functor.whiskerRight f.pip s.pip
  basePro := f.basePro.whiskerRight _
  proIP := f.proIP.whiskerRight _
  ipPIP := f.ipPIP.whiskerRight _

def whiskerLeft (f : t.Hom u) (s : Tunnel E C) : (s.comp t).Hom (s.comp u) where
  base := Functor.whiskerLeft s.base f.base
  pro := Functor.whiskerLeft s.pro f.pro
  ip := Functor.whiskerLeft s.ip f.ip
  pip := Functor.whiskerLeft s.pip f.pip
  basePro := f.basePro.whiskerLeft _
  proIP := f.proIP.whiskerLeft _
  ipPIP := f.ipPIP.whiskerLeft _

/-- Lift the natural transformation of base functors along the tunnels. -/
def lift (t u : Tunnel C D) (base : t.base ⟶ u.base) : t.Hom u :=
  let pro := Pro.liftNatTrans (t.basePro.restrict u.basePro base)
  let ip := Ind.liftNatTrans (t.proIP.restrict u.proIP pro)
  let pip := Pro.liftNatTrans (t.ipPIP.restrict u.ipPIP ip)
  { base, pro, ip, pip
    basePro := SqIso.Compatible.iff_restrict.mpr (Pro.liftNatTrans_app _)
    proIP := SqIso.Compatible.iff_restrict.mpr (Ind.liftNatTrans_app _)
    ipPIP := SqIso.Compatible.iff_restrict.mpr (Pro.liftNatTrans_app _) }

end Hom

instance : Category (Tunnel C D) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp f := Hom.ext (Category.id_comp f.base)
  comp_id f := Hom.ext (Category.comp_id f.base)
  assoc f g h := Hom.ext (Category.assoc f.base g.base h.base)

section
variable (C D)

def baseFunctor : Tunnel C D ⥤ (C ⥤ D) where
  obj := base
  map := Hom.base
  map_id _ := rfl
  map_comp _ _ := rfl

def proFunctor : Tunnel C D ⥤ (Pro C ⥤ Pro D) where
  obj := pro
  map := Hom.pro
  map_id _ := rfl
  map_comp _ _ := rfl

def ipFunctor : Tunnel C D ⥤ (IP C ⥤ IP D) where
  obj := ip
  map := Hom.ip
  map_id _ := rfl
  map_comp _ _ := rfl

def pipFunctor : Tunnel C D ⥤ (PIP C ⥤ PIP D) where
  obj := pip
  map := Hom.pip
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (baseFunctor C D).Faithful where
  map_injective := fun h => Hom.ext h

instance : (baseFunctor C D).Full where
  map_surjective f := ⟨Hom.lift _ _ f, rfl⟩

end

namespace Hom

variable {t} {u v : Tunnel C D}

lemma isIso_iff_base (f : t ⟶ u) : IsIso f ↔ IsIso f.base :=
  (isIso_iff_of_reflects_iso f (baseFunctor C D)).symm

@[simp] lemma id_base (t : Tunnel C D) : (𝟙 t : t ⟶ t).base = 𝟙 t.base := rfl
@[simp] lemma comp_base (f : t ⟶ u) (g : u ⟶ v) : (f ≫ g).base = f.base ≫ g.base := rfl

instance (f : t ⟶ u) [IsIso f] : IsIso f.base :=
  inferInstanceAs (IsIso ((baseFunctor C D).map f))

@[simp] lemma id_pro (t : Tunnel C D) : (𝟙 t : t ⟶ t).pro = 𝟙 t.pro := rfl
@[simp] lemma comp_pro (f : t ⟶ u) (g : u ⟶ v) : (f ≫ g).pro = f.pro ≫ g.pro := rfl

instance (f : t ⟶ u) [IsIso f] : IsIso f.pro :=
  inferInstanceAs (IsIso ((proFunctor C D).map f))

@[simp] lemma id_ip (t : Tunnel C D) : (𝟙 t : t ⟶ t).ip = 𝟙 t.ip := rfl
@[simp] lemma comp_ip (f : t ⟶ u) (g : u ⟶ v) : (f ≫ g).ip = f.ip ≫ g.ip := rfl

instance (f : t ⟶ u) [IsIso f] : IsIso f.ip :=
  inferInstanceAs (IsIso ((ipFunctor C D).map f))

@[simp] lemma id_pip (t : Tunnel C D) : (𝟙 t : t ⟶ t).pip = 𝟙 t.pip := rfl
@[simp] lemma comp_pip (f : t ⟶ u) (g : u ⟶ v) : (f ≫ g).pip = f.pip ≫ g.pip := rfl

instance (f : t ⟶ u) [IsIso f] : IsIso f.pip :=
  inferInstanceAs (IsIso ((pipFunctor C D).map f))

end Hom

def liftHom (t u : Tunnel C D) (f : t.base ⟶ u.base) : t ⟶ u := Hom.lift _ _ f

@[simp]
lemma liftHom_base (t u : Tunnel C D) (f : t.base ⟶ u.base) :
    (liftHom t u f).base = f := rfl

instance (t u : Tunnel C D) (f : t.base ⟶ u.base) [IsIso f] : IsIso (liftHom t u f) := by
  rw [Hom.isIso_iff_base, liftHom_base]
  infer_instance

def liftIso (t u : Tunnel C D) (f : t.base ≅ u.base) : t ≅ u where
  hom := liftHom t u f.hom
  inv := liftHom u t f.inv
  hom_inv_id := Hom.ext f.hom_inv_id
  inv_hom_id := Hom.ext f.inv_hom_id

/-- Canonical lift written in terms of `mapNatTrans`. -/
def stdHom [Abelian C] [Abelian D]
    {F G : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (f : F ⟶ G) :
    std F ⟶ std G where
  base := f
  pro := Pro.mapNatTrans f
  ip := IP.mapNatTrans f
  pip := PIP.mapNatTrans f
  basePro := SqIso.Compatible.iff_restrict.mpr (Pro.mapNatTrans_const f)
  proIP := SqIso.Compatible.iff_restrict.mpr (Ind.mapNatTrans_yoneda (Pro.mapNatTrans f))
  ipPIP := SqIso.Compatible.iff_restrict.mpr (Pro.mapNatTrans_const (IP.mapNatTrans f))

end Tunnel
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
