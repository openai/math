module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Transport.Rep.Cuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Ultra.Std

/-!
# Rank ultralimits: transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.SharedCat.Ultra

open _root_.CategoryTheory CategoryTheory Limits
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable (U : Ultra C)

/-- Transport by rank ultralimit. -/
@[instance_reducible]
def transport : Transport C U.UL where
  P := U.Bounded
  F := U.Q

abbrev Rep := U.transport.Rep

/-- Canonical representation. -/
@[instance_reducible]
def refl (A : U.UL) : U.Rep A.rep A :=
  ⟨A.bounded, Iso.refl A⟩

lemma hom_arrow (A B : U.UL) (f : ∀ i, A.rep i ⟶ B.rep i) :
    (U.refl A).Hom (U.refl B) f (U.arrow A B f) := by
  apply Transport.Rep.Hom.of_comm
  change U.arrow A B f ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

lemma sub_cut (A : U.UL) (S : ∀ i, Subobject (A.rep i)) :
    (U.refl A).Sub S (U.cut A S) := by
  rw [Transport.Rep.sub_iff, Transport.Rep.cut_def]
  change Subobject.push (𝟙 A) _ = _
  rw [Subobject.push_id]
  exact (U.cut_def A S).symm

/-- Transport by unrestricted rank ultralimit. -/
@[instance_reducible]
def rawTransport : Transport C U.Raw where
  P := ⊤
  F := (⊤ : ObjectProperty (∀ i, C i)).ι ⋙ U.rawQ
  leftExact := comp_preservesFiniteLimits _ _
  rightExact := comp_preservesFiniteColimits _ _

abbrev RawRep := U.rawTransport.Rep

@[instance_reducible]
def rawRefl (A : U.Raw) : U.RawRep A.rep A :=
  ⟨trivial, Iso.refl A⟩

lemma hom_rawArrow (A B : U.Raw) (f : ∀ i, A.rep i ⟶ B.rep i) :
    (U.rawRefl A).Hom (U.rawRefl B) f (U.rawArrow A B f) := by
  apply Transport.Rep.Hom.of_comm
  change U.rawArrow A B f ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

lemma sub_rawCut (A : U.Raw) (S : ∀ i, Subobject (A.rep i)) :
    (U.rawRefl A).Sub S (U.rawCut A S) := by
  rw [Transport.Rep.sub_iff, Transport.Rep.cut_def]
  change Subobject.push (𝟙 A) (Subobject.fmap ((⊤ : ObjectProperty (∀ i, C i)).ι ⋙ U.rawQ) ((U.rawRefl A).liftSub S)) = _
  rw [Subobject.push_id, Subobject.fmap_comp, rawCut_def]
  congr 1
  exact Subobject.ambient_fromAmbient ..

end BSD.SharedCat.Ultra

namespace BSD.SharedCat.Transport.Rep

open _root_.CategoryTheory CategoryTheory Limits Subobject
open Filter
open scoped ENNReal Topology

universe w v u

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)]
variable {U : Ultra C}

section

variable {X Y : ∀ i, C i} {A B : U.UL}
variable {x : U.Rep X A} {y : U.Rep Y B}
variable {f f' : ∀ i, X i ⟶ Y i} {a a' : A ⟶ B}
variable {S S' : ∀ i, Subobject (X i)} {T T' : Subobject A}

lemma bounded (x : U.Rep X A) : U.Bounded X := x.property

@[instance_reducible]
def base (x : U.Rep X A) : U.UL := ⟨X, x.bounded⟩

@[instance_reducible]
def baseIso (x : U.Rep X A) : x.base ≅ A := x.iso

lemma Hom.base_comm (h : x.Hom y f a) :
    U.arrow x.base y.base f ≫ y.baseIso.hom = x.baseIso.hom ≫ a := h.comm

lemma Sub.base_push (h : x.Sub S T) : (U.cut x.base S).push x.baseIso.hom = T := by
  rw [← h.eq, cut_def, Ultra.cut_def]
  rfl

lemma tendsto_len (x : U.Rep X A) :
    Tendsto (fun i => U.L i (X i)) U.u (𝓝 (ENNReal.ofReal (len A))) := by
  rw [← len_iso x.baseIso]
  exact U.tendsto_len _

lemma Sub.tendsto_size (h : x.Sub S T) :
    Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (ENNReal.ofReal (size T))) :=
  h.obj.tendsto_len

lemma Hom.tendsto_rk (h : x.Hom y f a) :
    Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 (ENNReal.ofReal (rk a))) :=
  h.image.tendsto_size

lemma Sub.tendsto_dirDist (h : x.Sub S T) (k : x.Sub S' T') :
    Tendsto (fun i => (U.L i).defect (S i) (S' i)) U.u (𝓝 (ENNReal.ofReal (dirDist T T'))) := by
  rw [← h.base_push, ← k.base_push, dirDist_push_of_mono]
  exact U.tendsto_dirDist x.base S S'

lemma Sub.le_eventually (h : x.Sub S T) (k : x.Sub S' T') (e : ∀ᶠ i in U.u, S i ≤ S' i) :
    T ≤ T' := by
  rw [← h.base_push, ← k.base_push]
  exact push_mono _ (U.cut_le _ e)

lemma Sub.eq_eventually (h : x.Sub S T) (k : x.Sub S' T') (e : ∀ᶠ i in U.u, S i = S' i) :
    T = T' := by
  rw [← h.base_push, ← k.base_push, U.cut_congr x.base e]

lemma Hom.eq_eventually (h : x.Hom y f a) (k : x.Hom y f' a')
    (e : ∀ᶠ i in U.u, f i = f' i) : a = a' := by
  rw [← cancel_epi x.baseIso.hom, ← h.base_comm, ← k.base_comm, U.arrow_congr x.base y.base e]

lemma Hom.congr_eventually (h : x.Hom y f a) (e : ∀ᶠ i in U.u, f i = f' i) :
    x.Hom y f' a :=
  ⟨(h.eq_eventually (x.hom_map y f') e).symm⟩

lemma Sub.congr_eventually (h : x.Sub S T) (e : ∀ᶠ i in U.u, S i = S' i) :
    x.Sub S' T :=
  ⟨(h.eq_eventually (x.sub_cut S') e).symm⟩

lemma Hom.mono_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, Mono (f i)) : Mono a :=
  kernel_eq_bot_iff.mp (h.kernel.eq_eventually x.bot (m.mono fun _ hi => kernel_eq_bot_iff.mpr hi))

lemma Hom.epi_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, Epi (f i)) : Epi a :=
  image_eq_top_iff.mp (h.image.eq_eventually y.top (m.mono fun _ hi => image_eq_top_iff.mpr hi))

lemma Hom.isIso_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, IsIso (f i)) : IsIso a :=
  (isIso_iff_mono_and_epi _).mpr ⟨h.mono_eventually (m.mono fun _ _ => inferInstance),
    h.epi_eventually (m.mono fun _ _ => inferInstance)⟩

lemma exists_sub (x : U.Rep X A) (T : Subobject A) : ∃ S, x.Sub S T := by
  obtain ⟨S, h⟩ := U.cut_surjective x.base (T.pull x.baseIso.hom)
  refine ⟨S, ⟨?_⟩⟩
  rw [← (x.sub_cut S).base_push, h, push_pull_of_epi]

end

section

variable {X Y : ∀ i, C i} {A B : U.Raw}
variable {x : U.RawRep X A} {y : U.RawRep Y B}
variable {f f' : ∀ i, X i ⟶ Y i} {a a' : A ⟶ B}
variable {S S' : ∀ i, Subobject (X i)} {T T' : Subobject A}

@[instance_reducible]
def rawBase (x : U.RawRep X A) : U.Raw := let _ := x; ⟨X⟩

@[instance_reducible]
def rawBaseIso (x : U.RawRep X A) : x.rawBase ≅ A := x.iso

lemma Hom.rawBase_comm (h : x.Hom y f a) :
    U.rawArrow x.rawBase y.rawBase f ≫ y.rawBaseIso.hom = x.rawBaseIso.hom ≫ a := h.comm

lemma Sub.rawBase_push (h : x.Sub S T) : (U.rawCut x.rawBase S).push x.rawBaseIso.hom = T := by
  have m : (U.rawRefl x.rawBase).Hom x (fun _ => 𝟙 _) x.rawBaseIso.hom := x.hom_iso
  exact ((U.sub_rawCut x.rawBase S).push m).eq_of h (fun _ => push_id _)

lemma tendsto_elen (x : U.RawRep X A) :
    Tendsto (fun i => U.L i (X i)) U.u (𝓝 (elen A)) := by
  rw [← elen_iso x.rawBaseIso]
  exact U.tendsto_raw _

lemma Sub.tendsto_esize (h : x.Sub S T) :
    Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (esize T)) :=
  h.obj.tendsto_elen

lemma Hom.tendsto_erk (h : x.Hom y f a) :
    Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 (erk a)) :=
  h.image.tendsto_esize

lemma Sub.tendsto_edefect (h : x.Sub S T) (k : x.Sub S' T') :
    Tendsto (fun i => (U.L i).defect (S i) (S' i)) U.u (𝓝 (edefect T T')) := by
  rw [← h.rawBase_push, ← k.rawBase_push, edefect_push_of_mono]
  exact U.tendsto_edefect x.rawBase S S'

lemma Sub.le_raw_eventually (h : x.Sub S T) (k : x.Sub S' T') (e : ∀ᶠ i in U.u, S i ≤ S' i) :
    T ≤ T' := by
  rw [← h.rawBase_push, ← k.rawBase_push]
  exact push_mono _ (U.rawCut_le _ e)

lemma Sub.eq_raw_eventually (h : x.Sub S T) (k : x.Sub S' T') (e : ∀ᶠ i in U.u, S i = S' i) :
    T = T' := by
  rw [← h.rawBase_push, ← k.rawBase_push, U.rawCut_congr x.rawBase e]

lemma Hom.eq_raw_eventually (h : x.Hom y f a) (k : x.Hom y f' a')
    (e : ∀ᶠ i in U.u, f i = f' i) : a = a' := by
  rw [← cancel_epi x.rawBaseIso.hom, ← h.rawBase_comm, ← k.rawBase_comm, U.rawArrow_congr x.rawBase y.rawBase e]

lemma Hom.congr_raw_eventually (h : x.Hom y f a) (e : ∀ᶠ i in U.u, f i = f' i) :
    x.Hom y f' a :=
  ⟨(h.eq_raw_eventually (x.hom_map y f') e).symm⟩

lemma Sub.congr_raw_eventually (h : x.Sub S T) (e : ∀ᶠ i in U.u, S i = S' i) :
    x.Sub S' T :=
  ⟨(h.eq_raw_eventually (x.sub_cut S') e).symm⟩

lemma Hom.mono_raw_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, Mono (f i)) : Mono a :=
  kernel_eq_bot_iff.mp (h.kernel.eq_raw_eventually x.bot (m.mono fun _ hi => kernel_eq_bot_iff.mpr hi))

lemma Hom.epi_raw_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, Epi (f i)) : Epi a :=
  image_eq_top_iff.mp (h.image.eq_raw_eventually y.top (m.mono fun _ hi => image_eq_top_iff.mpr hi))

lemma Hom.isIso_raw_eventually (h : x.Hom y f a) (m : ∀ᶠ i in U.u, IsIso (f i)) : IsIso a :=
  (isIso_iff_mono_and_epi _).mpr ⟨h.mono_raw_eventually (m.mono fun _ _ => inferInstance),
    h.epi_raw_eventually (m.mono fun _ _ => inferInstance)⟩

lemma exists_rawSub (x : U.RawRep X A) (T : Subobject A) : ∃ S, x.Sub S T := by
  obtain ⟨S, h⟩ := U.rawCut_surjective x.rawBase (T.pull x.rawBaseIso.hom)
  refine ⟨S, ⟨?_⟩⟩
  rw [← (x.sub_cut S).rawBase_push, h, push_pull_of_epi]

end

variable [∀ i, Length (C i)]
variable {X Y : ∀ i, C i} {S S' : ∀ i, Subobject (X i)}
variable {f : ∀ i, X i ⟶ Y i}

section
variable {w : I → ℝ}
variable {A B : U.UL} {a : A ⟶ B} {T T' : Subobject A}
variable {x : U.Rep X A} {y : U.Rep Y B}

lemma weighted_tendsto_len (x : U.Rep X A) (hw : U.ScaledBy w) :
    Tendsto (fun i => w i * len (X i)) U.u (𝓝 (len A)) := by
  rw [← len_iso x.baseIso]
  exact hw.tendsto_len x.base

lemma Sub.weighted_tendsto_size (h : x.Sub S T) (hw : U.ScaledBy w) :
    Tendsto (fun i => w i * size (S i)) U.u (𝓝 (size T)) :=
  h.obj.weighted_tendsto_len hw

lemma Hom.weighted_tendsto_rk (h : x.Hom y f a) (hw : U.ScaledBy w) :
    Tendsto (fun i => w i * rk (f i)) U.u (𝓝 (rk a)) :=
  h.image.weighted_tendsto_size hw

lemma Sub.weighted_tendsto_dirDist (h : x.Sub S T) (k : x.Sub S' T') (hw : U.ScaledBy w) :
    Tendsto (fun i => w i * dirDist (S i) (S' i)) U.u (𝓝 (dirDist T T')) := by
  rw [← h.base_push, ← k.base_push, dirDist_push_of_mono]
  exact hw.tendsto_dirDist x.base S S'

end

variable {u : Ultrafilter I}
variable {A B : (Ultra.std C u).UL} {a : A ⟶ B} {T T' : Subobject A}
variable {x : (Ultra.std C u).Rep X A} {y : (Ultra.std C u).Rep Y B}

lemma std_tendsto_len (x : (Ultra.std C u).Rep X A) :
    Tendsto (fun i => len (X i)) u (𝓝 (len A)) := by
  rw [← len_iso x.baseIso]
  exact Ultra.std_tendsto_len x.base

lemma Sub.std_tendsto_size (h : x.Sub S T) :
    Tendsto (fun i => size (S i)) u (𝓝 (size T)) :=
  h.obj.std_tendsto_len

lemma Hom.std_tendsto_rk (h : x.Hom y f a) :
    Tendsto (fun i => rk (f i)) u (𝓝 (rk a)) :=
  h.image.std_tendsto_size

lemma Sub.std_tendsto_dirDist (h : x.Sub S T) (k : x.Sub S' T') :
    Tendsto (fun i => dirDist (S i) (S' i)) u (𝓝 (dirDist T T')) := by
  rw [← h.base_push, ← k.base_push, dirDist_push_of_mono]
  exact Ultra.std_tendsto_dirDist x.base S S'

end BSD.SharedCat.Transport.Rep

end OAI.NumberTheory.BirchSwinnertonDyer
