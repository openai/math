module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Rename
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.GermTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.TowerTests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered.Vanishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Epic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Guard.Lift
public import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful
public import OAI.NumberTheory.BirchSwinnertonDyer.All

/-!
# Filtered vanishing for completed step germs

Lift γ from PIP to PP via its limit presentation, satisfying the
filtered hypotheses (reassembly available even with zero guard).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Opposite
open SharedCat P3.Stars

attribute [local instance_reducible] Tunnel.id
  IP.const PIP.const PIP.ofPro

universe v

variable {p : Cfg} {C : Type*} [Category.{v} C] [Abelian C]
  {X : Raw p C}

open Tail Panel
attribute [local instance] Abelian.hasFiniteBiproducts

lemma bin_right_ses {A B : C} (b : BinSum A B) : IsSES b.inr b.fst := by
  let s : (ShortComplex.mk b.inr b.fst b.inr_fst).Splitting :=
    ⟨b.snd, b.inl, b.inr_snd, b.inl_fst, (add_comm ..).trans b.total⟩
  exact s.shortExact.ses

namespace Valid

variable (x : Valid X)

abbrev γSys (s) := Sys.q.obj (x.hat s).down
abbrev γPP (s) := Sys.run.obj (x.γSys s)

lemma γ_good (s) : (x.γSys s).Good where
  strict := (Sys.strict_iff _).mpr (.of_forall fun _ _ h => (bin_right_ses ((x.hat s).split h)).mono)
  complete := by
    rw [Sys.complete_iff]
    change IsZero (limit (x.hat s).down)
    rw [IsZero.iff_id_eq_zero]
    apply limit.hom_ext
    rintro ⟨a⟩
    rw [id_comp, zero_comp]
    apply (x.hat s).ext
    intro _ h
    rw [zero_comp]
    exact (x.hat s).down_get (𝟭 _) (limit.cone (x.hat s).down) h


local notation "E" => Pro.map Ind.yoneda

def liftIso (s) :
    ((x.hat s).down ⋙ Pro.const) ⋙ E ≅ (x.hat s).down ⋙ PIP.ofPro :=
  NatIso.ofComponents (fun _ => Pro.mapConstIso _ _) (fun _ => Pro.mapConstIso_hom_naturality ..)

def liftCone (s) : Cone ((x.hat s).down ⋙ PIP.ofPro) :=
  (Cone.postcompose (x.liftIso s).hom).obj ((E).mapCone (limit.cone _))

def liftLimit (s) : IsLimit (x.liftCone s) :=
  (IsLimit.postcomposeHomEquiv _ _).symm (isLimitOfPreserves E (limit.isLimit _))

def ppIso (s) : (E).obj (x.γPP s) ≅ x.γ.obj s :=
  (x.liftLimit s).conePointUniqueUpToIso (x.panel s).hatGermLimit

def pπ (s) (a) : x.γPP s ⟶ Pro.const.obj ((x.hat s).obj a) := (x.γSys s).π a

@[reassoc] lemma ppIso_inc (s a) :
    (x.ppIso s).hom ≫ (x.panel s).hatInc a =
      (E).map (x.pπ s a) ≫ (Pro.mapConstIso _ _).hom :=
  (x.liftLimit s).conePointUniqueUpToIso_hom_comp (x.panel s).hatGermLimit (op a)


@[instance_reducible]
def γplus : p.Plays ⥤ Pro (Pro C) where
  obj := x.γPP
  map {s t} f := (E).preimage ((x.ppIso s).hom ≫ x.γ.map f ≫ (x.ppIso t).inv)
  map_id _ := by
    apply (E).map_injective
    rw [CategoryTheory.Functor.map_id, Functor.map_preimage, CategoryTheory.Functor.map_id, id_comp, Iso.hom_inv_id]
  map_comp _ _ := by
    apply (E).map_injective
    rw [Functor.map_preimage, Functor.map_comp, Functor.map_comp, Functor.map_preimage,
      Functor.map_preimage, assoc, assoc, assoc, Iso.inv_hom_id_assoc]

def γplusIso : x.γplus ⋙ E ≅ x.γ :=
  NatIso.ofComponents x.ppIso fun _ => by
    change (E).map ((E).preimage _) ≫ _ = _
    rw [Functor.map_preimage, assoc, assoc, Iso.inv_hom_id, comp_id]

variable {s t : p.Plays} {a b : ℝ}

lemma γplus_inc (f : s ⟶ t) (h : Flow s t a b) :
    x.γplus.map f ≫ x.pπ t b =
      x.pπ s a ≫ Pro.const.map (x.hatMove.go h) := by
  apply (E).map_injective
  rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (Pro.mapConstIso _ _).hom, assoc,
    ← ppIso_inc, assoc]
  rw [Pro.mapConstIso_hom_naturality, ← ppIso_inc_assoc]
  have e : (E).map (x.γplus.map f) ≫ (x.ppIso t).hom =
      (x.ppIso s).hom ≫ x.γ.map f := x.γplusIso.hom.naturality f
  rw [← assoc, e, assoc, x.γ_map_inc f h]
  rfl


def γisoSpot (q : Spot p) :
    (x.hatMove.descending q ⋙ Sys.q) ⋙ Sys.run ≅
      (restrict q.ok).obj x.γplus :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {s t} f => by
    erw [Iso.refl_hom, Iso.refl_hom, comp_id, id_comp]
    change Sys.run.map (Sys.q.map _) =
      x.γplus.map (show q.play s ⟶ q.play t from homOfLE f.le)
    rw [Sys.run_q_map]
    refine Sys.ext_π (X := x.γSys (q.play t)) (.of_forall fun a => ?_)
    exact (limMap_π (Functor.whiskerRight ((x.hatMove.descending q).map f) Pro.const)
      (op a)).trans (x.γplus_inc _ ((q.elem f).flow le_rfl)).symm)

variable (A : Set ℝ)

def γfiltered : Filtered (p.block A x.γplus) where
  root i := x.hatMove.descending (p.patchFixed A i) ⋙ Sys.q
  good _ _ := x.γ_good _
  iso i := x.γisoSpot (p.patchFixed A i)

lemma γroot_tests (i) : StarTests X ((x.γfiltered A).root i) :=
  (StarTests.pointwise (S := x.hatMove.descending (p.patchFixed A i))
    (fun _ => x.hat_stripe_tests _ _)).post Sys.q


lemma γBasic : (x.γfiltered A).Basic where
  epic i := (x.γroot_tests A i).shrink.epic ((p.patch_stage A).domain.habitat.fixed i)
    (x.γroot_tests A i).empty
  shrink i := (x.γroot_tests A i).shrink
  empty i := (x.γroot_tests A i).empty
  guard i c h _ _ := .of_pullback_target ((x.γroot_tests A i).pullback c h)

lemma γInsert {r} (h : StableOn X r A) :
    (x.γfiltered A).Insert p.span p.bw := by
  intro i
  let q := p.patchFixed A i
  apply tower_insert (x.hatMove.descending q)
  intro a
  let I : Slab := ⟨a,a+1⟩
  refine ⟨x.sight.slice q I ⋙ Pro.const, {
    app := fun s => (x.hat (q.play s)).tip a (a+1)
    naturality := fun _ _ f => x.hatMove.get ((q.elem f).flow le_rfl)
      le_rfl le_rfl ((q.elem f).pass le_rfl)
  }, fun s => bin_right_ses ((x.hat (q.play s)).split (by linarith)), ?_⟩
  exact (((x.slice_tests q I).insert h le_rfl (fun _ u => p.patch_axes A u.1))).post Pro.const


lemma pass_with_delay {s t : Scene} {d e : ℝ} (h : Flow s t a b) (ne : t.mask.Nonempty)
    (hd : Aster.Delay d s t) (he : e < d) (k : ℝ) :
    Pass s t ⟨a,k⟩ ⟨b,k+e⟩ where
  le := h.le
  narrow eq := by
    have h0 : d ≤ 0 := by
      obtain ⟨x,hx⟩ := ne
      simpa only [eq, sub_self] using hd x hx
    exact ⟨h.narrow eq, add_le_of_nonpos_right (he.le.trans h0)⟩
  move n := by
    have bound : tsupport (t.wind s.root () : ℝ → ℝ) ⊆ Set.Ici d := by
      refine closure_minimal ?_ isClosed_Ici
      intro x hx
      have hx' : 0 < t.wind s.root () x :=
        ((t.wind s.root ()).nonneg x).lt_of_ne (Ne.symm hx)
      obtain ⟨v,g,q,rfl,-⟩ := t.vary_leaf ne ⟨h.le.1 s.root_mem,n⟩ hx'
      obtain ⟨u,hu,rfl,-⟩ := t.positive_iff.mp q
      exact hd u hu
    refine ⟨(h.thin n).1, (h.thin n).2, fun x hx => ⟨h.move n x hx, ?_⟩⟩
    exact sub_lt_iff_lt_add.mpr (by change k + e < k + x; linarith [show d ≤ x from bound hx])


variable {d e : ℝ}

def dMap (h : Flow s t a b) (e k : ℝ) :
    (x.hat s).obj k ⟶ (x.hat t).obj (k+e) :=
  (x.hat s).jump k a ≫ x.hatMove.go h ≫ (x.hat t).jump b (k+e)

lemma dMap_jump (h : Flow s t a b) (ne : t.val.mask.Nonempty)
    (hd : Aster.Delay d s.val t.val) (he : e < d) (k : ℝ) (hk : b ≤ k+e) :
    x.dMap h e k ≫ (x.hat t).jump (k+e) b =
      (x.hat s).jump k a ≫ x.hatMove.go h := by
  have z : ((x.hat s).jump k a ≫ x.hatMove.go h) ≫ (x.hat t).tip b (k+e) = 0 := by
    rw [Roll.tip, assoc,
      x.hatMove.get h le_rfl le_rfl (pass_with_delay h ne hd he k),
      Roll.jump_get_zero_assoc (I := ⟨a,k⟩) _ le_rfl le_rfl, zero_comp]
  have w := ((x.hat s).jump k a ≫ x.hatMove.go h) ≫= (x.hat t).total hk
  rw [Preadditive.comp_add, ← assoc, z, zero_comp, zero_add, comp_id, assoc] at w
  rw [dMap, assoc, assoc]
  exact w


@[reassoc] lemma pπ_jump (a b : ℝ) :
    x.pπ s a ≫ Pro.const.map ((x.hat s).jump a b) = x.pπ s b :=
  (x.hat s).down_jump _ (limit.cone _) a b

lemma pπ_dMap (f : s ⟶ t) (h : Flow s t a b) (e k : ℝ) :
    x.γplus.map f ≫ x.pπ t (k+e) =
      x.pπ s k ≫ Pro.const.map (x.dMap h e k) := by
  rw [dMap, Functor.map_comp, Functor.map_comp, pπ_jump_assoc, ← assoc, ← x.γplus_inc f h,
    assoc, pπ_jump]

def γmodel (s) : Model (x.γplus.obj s) where
  sys := x.γSys s
  good := x.γ_good s
  iso := .refl _

lemma γmodel_π (s a) : (x.γmodel s).π a = x.pπ s a := id_comp _


lemma dMap_nat (h : Flow s t a b) (ne : t.val.mask.Nonempty)
    (hd : Aster.Delay d s.val t.val) (he : e < d) {k l : ℝ} (hk : b ≤ k+e) (p : k ≤ l) :
    (x.hat s).jump l k ≫ x.dMap h e k =
      x.dMap h e l ≫ (x.hat t).jump (l+e) (k+e) := by
  have : Mono ((x.hat t).jump (k+e) b) := (bin_right_ses ((x.hat t).split hk)).mono
  rw [← cancel_mono ((x.hat t).jump (k+e) b), assoc, assoc,
    Roll.jump_jump _ (show k+e ≤ l+e from by linarith),
    x.dMap_jump h ne hd he _ hk, x.dMap_jump h ne hd he _ (by linarith),
    Roll.jump_jump_assoc _ p]

lemma γdelay (f : s ⟶ t) (ne : t.val.mask.Nonempty)
    (hd : Aster.Delay d s.val t.val) (he : e < d) :
    Model.Delay (x.γmodel s) (x.γmodel t) (x.γplus.map f) e := by
  obtain ⟨a,b,h⟩ := Orbit.flow f
  refine Model.lifts_of_level (x.dMap h e) ?_ (.of_forall fun k => ?_)
  · filter_upwards [Filter.eventually_ge_atTop (b-e)] with k hk l hl
    exact x.dMap_nat h ne hd he (by linarith) hl
  · rw [Model.shift_π, γmodel_π, γmodel_π]
    exact x.pπ_dMap f h e k

lemma γSpeed : (x.γfiltered A).Speed := by
  intro s t f d e ne hd he
  exact x.γdelay (s := ⟨_,p.patch_ok A _ s.property⟩)
    (t := ⟨_,p.patch_ok A _ t.property⟩) (homOfLE f.le) ne hd he


end Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
