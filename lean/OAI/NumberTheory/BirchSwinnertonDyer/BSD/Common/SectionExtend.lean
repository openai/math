module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SingleCover
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LineEval

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open AlgebraicGeometry CategoryTheory Filter
set_option autoImplicit false

/-! ## Section extension from a basic open

On a quasi-compact separated scheme, a section on D(s) extends
after multiplying by a sufficiently high power of s (allowing
line bundle twists). Similarly for equality. Proof via single
affine covers. -/

variable {R S : Type} [CommRing R] [CommRing S]

namespace LineMod.Trans

variable [Algebra R S] {M : LineMod R} {N : LineMod S}
variable (f : Trans (algebraMap R S) M N) (W : Submonoid R) [IsLocalization W S]

lemma localization :
    (∀ y : N, ∃ (r : W) (x : M), f x = algebraMap R S r • y) ∧
    (∀ {x₁ x₂}, f x₁ = f x₂ → ∃ r : W, (r:R) • x₁ = (r:R) • x₂) := by
  let := Module.compHom N (algebraMap R S)
  let : IsScalarTower R S N := ⟨fun r s y =>
    (congrArg (· • y) (Algebra.smul_def r s)).trans (mul_smul _ _ _)⟩
  have := (isLocalizedModule_iff_isBaseChange W S _).mpr f.isBaseChange
  constructor
  · intro y
    obtain ⟨⟨x,r⟩,e⟩ := IsLocalizedModule.surj W f.restrict y
    exact ⟨r,x,e.symm⟩
  · exact fun h => IsLocalizedModule.exists_of_eq (f := f.restrict) h

end LineMod.Trans

variable {X : Sch R} {p q : X.Arg}
namespace LineBundle

open LineMod
variable {L M : LineBundle X}

lemma transport_tmul (i : p ⟶ q) (a : M.modAt p) (b : L.modAt p) :
    (M*L).transport i (tmul a b) = tmul (M.transport i a) (L.transport i b) :=
  Trans.tensor_tmul ..

namespace Section

variable (s : L.Section)

abbrev coordAt (d : (L.modAt p).Frame) := d.coord (s.atArg p)

lemma isUnit_coordAt (d : (L.modAt p).Frame) (i : p ⟶ q) :
    IsUnit (i.φ (s.coordAt d)) ↔ s.basicOpen.contains q.x := by
  rw [coordAt,(L.transport i).coord,s.transport,← isFrame_one]
  exact isFrame_equiv (P := 1) ..

lemma pow_atArg (d : (L.modAt p).Frame) (n : ℕ) :
    (s.pow n).atArg p = (s.coordAt d)^n • (d.pow n).val := by
  apply (d.pow n).coord.injective
  change (d.pow n).coord (tpow (s.atArg p) n) = _
  simp [coordAt]

lemma tmul_pow_atArg (d : (L.modAt p).Frame) (a : M.modAt p) (n : ℕ) :
    tmul a ((s.pow n).atArg p) = tmul ((s.coordAt d)^n • a) (d.pow n).val := by
  rw [s.pow_atArg d]
  exact (TensorProduct.smul_tmul ..).symm

private lemma local_eq (d : (L.modAt p).Frame) (a b : M.modAt p)
    (h : ∀ {q : X.Arg} (i : p ⟶ q), s.basicOpen.contains q.x →
      M.transport i a = M.transport i b) :
    ∀ᶠ n : ℕ in atTop, tmul a ((s.pow n).atArg p) = tmul b ((s.pow n).atArg p) := by
  let f := s.coordAt d
  let T := Localization.Away f
  let i := p.to (.of (algebraMap p T))
  have e := h i ((s.isUnit_coordAt d i).mp (IsLocalization.Away.algebraMap_isUnit f (S := T)))
  obtain ⟨⟨_,m,rfl⟩,hm⟩ := (Trans.localization (S:=T) (M.transport i) (.powers f)).2 e
  change f^m • a = f^m • b at hm
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [s.tmul_pow_atArg d, s.tmul_pow_atArg d]
  congr 1
  rw [← Nat.sub_add_cancel hn,pow_add,mul_smul,mul_smul,hm]

theorem eventually_mul_pow_eq [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]
    {u v : M.Section} (h : u.pull s.basicOpen.ι = v.pull s.basicOpen.ι) :
    ∀ᶠ n : ℕ in atTop, u.mul (s.pow n) = v.mul (s.pow n) := by
  obtain ⟨H,⟨d⟩⟩ := Sch.SingleCover.exists_ctx L.frameCtx
  have e := s.local_eq d (u.atArg H.p) (v.atArg H.p) fun {q} i hq => by
    rw [u.transport,v.transport]
    exact congrArg (fun t => t.app ⟨q.x,hq⟩) h
  exact e.mono fun _ g => H.section_ext g

variable {U : X.OpenSub}

private def ExtendsAt (a : M.modAt p) (t : (M.pull U.ι).Section) : Prop :=
  ∀ {q : X.Arg} (i : p ⟶ q) (h : U.contains q.x),
    M.transport i a = t.app ⟨q.x,h⟩

private lemma ExtendsAt.tmul {a : M.modAt p} {t : (M.pull U.ι).Section}
    (ha : ExtendsAt a t) :
    ExtendsAt (M := M*L) (tmul a (s.atArg p)) (t.mul (s.pull U.ι)) := by
  intro q i h
  rw [transport_tmul, ha i h, s.transport]
  rfl

private lemma open_transport (t : (M.pull U.ι).Section) (i : p ⟶ q)
    (hp : U.contains p.x) (hq : U.contains q.x) :
    M.transport i (t.app ⟨p.x,hp⟩) = t.app ⟨q.x,hq⟩ :=
  t.naturality (x:=⟨p.x,hp⟩) (y:=⟨q.x,hq⟩) i.φ i.base.w (Subtype.ext i.comm)

private lemma ExtendsAt.global {u : M.Section} {t : (M.pull U.ι).Section}
    (ha : ExtendsAt (u.atArg p) t) (hp : p.Covers) :
    u.pull U.ι = t := by
  apply (hp.ctx.pull U.ι).section_ext
  intro q i
  exact (u.transport i).symm.trans (ha i q.x.property)

/-- If extension exists on a trivializing single cover, the discrepancy
on the overlap can be killed by a further power, giving extension globally. -/
private lemma eventual_of_local {H : X.SingleCover} (d : (L.modAt H.p).Frame)
    {t : (M.pull s.basicOpen.ι).Section}
    {a : M.modAt H.p} (ha : ExtendsAt a t) :
    ∀ᶠ n : ℕ in atTop, ∃ u : (M*L^n).Section,
      u.pull s.basicOpen.ι = t.mul ((s.pow n).pull s.basicOpen.ι) := by
  have e := s.local_eq ((L.transport H.i).frame d) (M.transport H.i a) (M.transport H.j a)
    (fun k h => by rw [transport_transport,transport_transport,ha _ h,ha _ h])
  filter_upwards [e] with n hn
  obtain ⟨u,hu⟩ := H.section_desc (L := M*L^n) (v := tmul a ((s.pow n).atArg H.p)) (by
    simpa only [transport_tmul,Section.transport] using hn)
  refine ⟨u,ExtendsAt.global ?_ H.covers⟩
  rw [hu]
  exact ha.tmul (s.pow n)

variable (t : (M.pull s.basicOpen.ι).Section)

/-- Extension after twisting, locally at a given affine argument
where L is trivial. -/
private lemma exists_local (d : (L.modAt p).Frame) :
    ∃ (n : ℕ) (a : (M*L^n).modAt p), ExtendsAt a (t.mul ((s.pow n).pull s.basicOpen.ι)) := by
  let f := s.coordAt d
  let T := Localization.Away f
  let q := p.under (.of (algebraMap p T))
  let i : p ⟶ q := p.to _
  have hq := (s.isUnit_coordAt d i).mp (IsLocalization.Away.algebraMap_isUnit f (S := T))
  let b := t.app ⟨q.x,hq⟩
  obtain ⟨⟨_,n,rfl⟩,a,e⟩ := (Trans.localization (S:=T) (M.transport i) (.powers f)).1 b
  change M.transport i a = i.φ (f^n) • b at e
  refine ⟨n,tmul a (d.pow n).val,?_⟩
  let u : ((M*L^n).pull s.basicOpen.ι).Section := t.mul ((s.pow n).pull s.basicOpen.ι)
  have g : (M*L^n).transport i (tmul a (d.pow n).val) = u.app ⟨q.x,hq⟩ := by
    change _ = tmul b ((s.pow n).atArg q)
    rw [transport_tmul,e, ← (s.pow n).transport i, s.pow_atArg d, Trans.map_smul]
    exact TensorProduct.smul_tmul ..
  intro r k hr
  have hu := (s.isUnit_coordAt d k).mpr hr
  let j := Sch.Arg.factor i k (IsLocalization.Away.lift f hu)
    (RingHom.ext (IsLocalization.Away.lift_eq _ hu))
  have hj : i ≫ j = k := Sch.Arg.hom_ext (RingHom.ext (IsLocalization.Away.lift_eq _ hu))
  rw [← hj,← transport_transport,g]
  exact open_transport u j hq hr

private theorem combine {m n : ℕ}
    {u : (M*L^m*L^n).Section}
    (hu : u.pull s.basicOpen.ι =
      (t.mul ((s.pow m).pull s.basicOpen.ι)).mul ((s.pow n).pull s.basicOpen.ι)) :
    ∃ v : (M*L^(m+n)).Section,
      v.pull s.basicOpen.ι = t.mul ((s.pow (m+n)).pull s.basicOpen.ι) := by
  let e := (Iso.assoc M (L^m) (L^n)).trans ((Iso.refl M).tensor (Iso.powAdd L m n))
  refine ⟨e.sections u, Section.ext ?_⟩
  rintro _ _ _ ⟨x,hx⟩
  let d : (L.fiber x).Frame := ⟨_,hx⟩
  let a : M.fiber x := t.app ⟨x,hx⟩
  have h : u.app x = tmul (tmul a (tpow d.val m)) (tpow d.val n) :=
    congrArg (fun w => w.app ⟨x,hx⟩) hu
  change e.app x (u.app x) = tmul a (tpow d.val _)
  rw [h, ← Frame.val_pow,← Frame.val_pow,← Frame.val_pow,← Frame.map_powAdd]
  change tcongr (LinearEquiv.refl ..) ((L.fiber x).powAdd m n)
    (((M.fiber x).assoc ((L.fiber x)^m) ((L.fiber x)^n))
      (tmul (tmul a (d.pow m).val) (d.pow n).val)) = _
  rw [assoc_tmul,tcongr_tmul]; rfl

/-- Sections on D(s) extend after multiplication by a high power of s. -/
theorem eventually_extend [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom] :
    ∀ᶠ n : ℕ in atTop, ∃ u : (M*L^n).Section,
      u.pull s.basicOpen.ι = t.mul ((s.pow n).pull s.basicOpen.ι) := by
  obtain ⟨H,⟨d⟩⟩ := Sch.SingleCover.exists_ctx L.frameCtx
  obtain ⟨m,a,ha⟩ := s.exists_local t d
  rw [← map_add_atTop_eq_nat m, eventually_map]
  filter_upwards [s.eventual_of_local d ha] with n hn
  obtain ⟨u,hu⟩ := hn
  rw [Nat.add_comm]
  exact s.combine t hu

end Section
end LineBundle

/-! ### Divisorial families -/

namespace Sch

universe u

/-- Every point is contained in an affine basic open, for
some member of the given family of lines. -/
def DivisorialFamily {ι : Type u} (L : ι → LineBundle X) : Prop :=
  ∀ p : X.scheme.left, ∃ (i : ι) (s : (L i).Section),
    p ∈ s.basicOpen.opens ∧ s.basicOpen.obj.Aff

def Divisorial (X : Sch R) : Prop := DivisorialFamily (X := X) id

lemma DivisorialFamily.bc {ι : Type u} {L : ι → LineBundle X}
    (h : DivisorialFamily L) (f : R →+* S) :
    DivisorialFamily (fun i => (L i).bc f) := by
  intro p
  obtain ⟨i,s,hp,hA⟩ := h (X.bcProj f p)
  refine ⟨i,s.bc f,?_⟩
  rw [LineBundle.Section.basicOpen_bc, OpenSub.opens_bc, OpenSub.obj_bc]
  exact ⟨hp,inferInstance⟩

def Arg.global (X : Sch R) [X.Aff] : X.Arg := Arg.of X.gpt

def Arg.fromGlobal [X.Aff] (p : X.Arg) : global X ⟶ p :=
  hom _ (eval_over _) (map_eval_gpt _)

lemma Arg.fromGlobal_comp [X.Aff] (i : p ⟶ q) :
    p.fromGlobal ≫ i = q.fromGlobal :=
  hom_ext (RingHom.ext fun a => (Arg.eval_map i a).symm)
end Sch

namespace LineBundle

open Sch

variable (M : LineBundle X)

def affineSection [X.Aff] (a : M.fiber X.gpt) : M.Section where
  app x := M.transport (Arg.of x).fromGlobal a
  naturality i h e := (M.transport_transport (Arg.fromGlobal _) (Arg.hom i h e) a).trans (by rw [Arg.fromGlobal_comp])

lemma exists_basicOpen_aff [X.Aff] (p : X.scheme.left) :
    ∃ s : M.Section, p ∈ s.basicOpen.opens := by
  obtain ⟨_,_,_,_,x,rfl⟩ := Sch.exists_support_ac p
  simp only [← OpenSub.contains_local, Section.mem_basicOpen_field]
  by_contra! h
  let d : (M.fiber x).Frame := Classical.ofNonempty
  apply ((M.fiber x).isFrame_field _).mp d.spans
  generalize d.val = a
  induction a using (M.transport (Arg.of x).fromGlobal).ind
  · rename_i b; exact h (M.affineSection b)
  · rfl
  · simp_all
  · simp_all

variable [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]

open Section

lemma eventual_support {L : LineBundle X} (s : L.Section)
    [s.basicOpen.obj.Aff] {p : X.scheme.left} (hp : p ∈ s.basicOpen.opens) :
    ∃ V : X.scheme.left.Opens, p ∈ V ∧
      ∀ᶠ n : ℕ in atTop, ∃ t : (M * L^n).Section, V ≤ t.basicOpen.opens := by
  let u := s.basicOpen.ι
  obtain ⟨x,rfl⟩ : p ∈ Set.range u.scheme.left := by rw [OpenSub.range_ι]; exact hp
  obtain ⟨t,hx⟩ := (M.pull u).exists_basicOpen_aff x
  refine ⟨⟨_, u.scheme.left.isOpenEmbedding.isOpenMap _ t.basicOpen.opens.isOpen⟩,
    ⟨x,hx,rfl⟩,?_⟩
  filter_upwards [s.eventually_extend t] with n hn
  obtain ⟨v,h⟩ := hn
  suffices (v.basicOpen.pull u).opens = t.basicOpen.opens by
    rw [OpenSub.opens_pull] at this
    exact ⟨v,Set.image_subset_iff.mpr (show t.basicOpen.opens ≤ _ from this.ge)⟩
  have hf : ((s.pow n).pull u).IsFrame := ((s.pow n).pull u).isFrame_iff.mpr fun x => by
    let d := s.isFrame_basicOpen.frame x
    change ((L.fiber x.val)^n).IsFrame (LineMod.tpow d.val n)
    rw [← LineMod.Frame.val_pow]
    exact (d.pow n).spans
  rw [← basicOpen_pull,h,basicOpen_mul,show _ = ⊤ from hf, inf_top_eq]

lemma eventually_covered {ι : Type*} {L : ι → LineBundle X} (h : DivisorialFamily L) :
    ∃ (I : Type) (_ : Finite I) (a : I → ι),
      ∀ᶠ n : ℕ in atTop, ∃ t : (j : I) → (M * L (a j)^n).Section,
        ⨆ j, (t j).basicOpen = ⊤ := by
  have hp (p : X.scheme.left) :
      ∃ (i : ι) (V : X.scheme.left.Opens), p ∈ V ∧
        ∀ᶠ n : ℕ in atTop, ∃ t : (M * L i^n).Section, V ≤ t.basicOpen.opens := by
    obtain ⟨i,s,hs,ha⟩ := h p
    exact ⟨i,M.eventual_support s hs⟩
  choose i V hV ht using hp
  have := QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _ (fun p => (V p).isOpen)
    (fun p _ => Set.mem_iUnion.mpr ⟨p,hV p⟩)
  refine ⟨I,inferInstance,fun j => i j,?_⟩
  filter_upwards [eventually_all.mpr (fun j : I => ht j)] with n hn
  choose t ht using hn
  refine ⟨t,OpenSub.opens_injective ?_⟩
  rw [OpenSub.opens_iSup,OpenSub.opens_top]
  refine top_unique fun p _ => ?_
  obtain ⟨j,hj,e⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ p))
  exact (le_iSup (fun k : I => (t k).basicOpen.opens) (⟨j,hj⟩ : I)) (ht _ e)

end LineBundle
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
