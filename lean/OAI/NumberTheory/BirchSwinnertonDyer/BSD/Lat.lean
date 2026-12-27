module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.RankMap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Rank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.PiControl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.ImageControl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lat.Series

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory BSD.Bound
open Filter Topology

universe v u₀


namespace BSD.P3.Vol.Lat

/-! ## Rank tameness on lattices

The ordinary system: `Lat.tameSys P`. Tame objects are
controlled families, maps are tame families.

We also allow omitting the object condition (system
`Lat.sys P false`). This aids transfer (of rank completeness,
for example) without a control hypothesis on the lattice.
-/

open Depth

variable {P : Probe.{u₀}}

instance : IntegralCat (Lat P) where
  subgroup := integralAddSubgroup
  comp_mem := Hom.Integral.comp

theorem intMap_iff {X Y : Lat P} {f : X ⟶ Y} :
    IntMap f ↔ f.Integral := Iff.rfl

theorem intObj (X : Lat P) : IntObj X := integral_id X

variable [P.Saturated]

instance : RankCat (Lat P) where
  rk := Hom.rank
  rk_nonneg := Hom.rank_nonneg
  rk_eq_zero := rank_eq_zero_iff
  rk_add_le := rank_add
  rk_comp_le_left := rank_comp_le_left
  rk_comp_le_right := rank_comp_le_right

theorem rk_eq {X Y : Lat P} (f : X ⟶ Y) : RankCat.rk f = f.rank := rfl

variable {I : Type} {u : I → ℝ} {X Y : I → Lat P}

variable (P) in
def sys (healthy : Bool) : TameSys (Lat P) where
  GoodObj u X := if healthy then Controlled u X else True
  GoodMap u := Tame u

variable (P) in
abbrev tameSys := sys P true

theorem goodObj_iff :
    (tameSys P).GoodObj u X ↔ Controlled u X := Iff.rfl

variable {b : Bool}

theorem sys_obj :
    (sys P b).GoodObj u X ↔ (b = true → Controlled u X) := by cases b <;> simp [sys]

theorem sys_map {f : ∀ i, X i ⟶ Y i} :
    (sys P b).GoodMap u f ↔ Tame u f := Iff.rfl

instance : (sys P b).Law where
  obj_reindex h e := sys_obj.mpr (fun a => (sys_obj.mp h a).reindex e)
  obj_mono h e := sys_obj.mpr (fun a => (sys_obj.mp h a).mono e)
  obj_empty := sys_obj.mpr (fun _ => ⟨0,fun _ _ i => isEmptyElim i⟩)
  obj_glue p h k := sys_obj.mpr (fun a => .cases p (sys_obj.mp h a) (sys_obj.mp k a))
  reindex h e := Tame.reindex h e
  mono h e := Tame.mono h e
  glue := Tame.cases
  zero := Tame.zero
  id _ := Tame.id
  neg := Tame.neg
  add := Tame.add
  comp := Tame.comp
  sum := Tame.sum
  chain_pos hn _ := Tame.chain hn

instance : (sys P b).Scalars ℚ where
  smul := Tame.smul

private theorem limit_aux {f : ∀ i, ℕ → (X i ⟶ Y i)}
    (hf : Tame (fun p : I × ℕ => |u p.1| + p.2) (fun p => f p.1 p.2))
    (he : ∀ i n, (f i (n+1) - f i n).rank ≤ Real.exp (-(n : ℝ))) :
    ∃ g, Tame u g ∧ (∀ i, Tendsto (f i) atTop (𝓝 (g i))) ∧
      ((∀ i n, (f i n).Integral) → ∀ i, (g i).Integral) := by
  exact (exists_limit_rank (F:=f) hf he).imp (fun _ ⟨a,b,c⟩ =>
    ⟨a,fun i => RankCat.tendsto_iff_rk.mpr (b i),fun k i => c i (k i)⟩)
instance : (sys P b).RankComplete where
  complete _ _ hf he :=
    let ⟨g,hg,eg,_⟩ := limit_aux hf he
    ⟨g,hg,eg⟩

instance : (sys P b).integral.RankComplete where
  complete _ _ hf he :=
    let ⟨g,hg,eg,hi⟩ := limit_aux hf.1 he
    ⟨g,⟨hg,hi (fun i n => hf.2 (i,n))⟩,eg⟩

section Pack

open Log
open CategoryTheory.Limits

theorem idemImage_exists {X : Lat P} (e : X ⟶ X) (h : e ≫ e = e) :
    Nonempty (Image e) := by
  let m : Matrix Unit Unit (End X.arch) := Matrix.of fun _ _ => e.arch
  have hm : m * m = m := by
    apply Matrix.ext; intro i j
    rw [Matrix.mul_apply, Fintype.sum_unique]
    exact congrArg Hom.arch h
  let A := Raw.mk (Log.Shape.of Unit) m hm
  obtain ⟨S,hS⟩ := Ban.exists_ball_frame A
  have r : S.proj () ≫ S.incl () = 𝟙 _ :=
    (Fintype.sum_unique (fun i : Unit => S.proj i ≫ S.incl i)).symm.trans S.total
  have r' : (S.proj ()).hom ≫ (S.incl ()).hom = 𝟙 _ :=
    congrArg Ban.Hom.hom r
  refine ⟨⟨_,S.incl (),S.proj (),S.incl_proj () (), epi_of_epi_fac r',
    mono_of_mono_fac r', fun t => (hS t).trans ?_⟩⟩
  exact iInf_const (ι:=Unit) (a:=(X.arch.ball t).preimage (S.proj ()).hom)

def idemImage {X : Lat P} (e : X ⟶ X) (h : e ≫ e = e) : Image e :=
  Classical.choice (idemImage_exists e h)

variable (P) in
/-- Finite sums and retracts of lattices. -/
@[instance_reducible]
def pack : Pack (Lat P) where
  sum := pi
  ι := ι
  π := π
  ι_π_self := by
    classical
    intros; rw [ι_π, _root_.dite_eq_left rfl]; rfl
  ι_π_ne X _ _ h := by
    classical
    rw [ι_π, _root_.dite_eq_right h]
  total := pi_total
  im e h := (idemImage e h).lat
  incl e h := (idemImage e h).incl
  proj e h := (idemImage e h).proj
  proj_incl e h := (idemImage e h).fac
  incl_proj e h := (idemImage e h).incl_proj h

instance : (sys P b).Packs (pack P) where
  sum {I u J} _ X hc h := by
    let : ∀ i, Fintype (J i) := fun _ => Fintype.ofFinite _
    simp only [Nat.card_eq_fintype_card] at hc
    exact sys_obj.mpr fun a => Controlled.pi (X:=X) hc (sys_obj.mp h a)
  ι {_ _ J _ X} _ _ := tame_ι (X:=fun p : Sigma J => X p.1) Sigma.snd
  π {_ _ J _ X} _ _ := tame_π (X:=fun p : Sigma J => X p.1) Sigma.snd
  im h hx he := sys_obj.mpr fun a =>
    (sys_obj.mp hx a).image (sys_obj.mp hx a) he (fun i => idemImage _ (h i))
  incl h _ _ := Tame.image_incl fun i => idemImage _ (h i)
  proj h _ he := Tame.image_proj (fun i => idemImage _ (h i)) he

instance : (TameSys.onlyInt (Lat P)).Packs (pack P) where
  sum _ _ _ := intObj _
  ι _ _ _ := integral_ι ..
  π _ _ _ := integral_π ..
  im _ _ _ _ := intObj _
  incl h _ _ i := (idemImage _ (h i)).integral_incl
  proj h _ he i := (idemImage _ (h i)).integral_proj.mpr (he i)

instance : (TameSys.onlyClear (Lat P)).Packs (pack P) where
  sum _ _ _ := intObj _
  ι _ _ := Clearance.const Nat.one_pos (fun _ => by rw [one_smul]; exact integral_ι ..)
  π _ _ := Clearance.const Nat.one_pos (fun _ => by rw [one_smul]; exact integral_π ..)
  im _ _ _ _ := intObj _
  incl h _ _ := Clearance.const Nat.one_pos (fun i => by
    rw [one_smul]; exact (idemImage _ (h i)).integral_incl)
  proj {I u X e} h _ he :=
    Clearance.imp he fun i d _ hi => by
      change (d • (idemImage _ (h i)).proj).Integral
      rw [Hom.integral_iff_denom, Image.denom_nsmul_proj, ← Hom.integral_iff_denom]
      exact hi

end Pack
end BSD.P3.Vol.Lat

namespace BSD.TameSys

section Inter

/-! Pack closure for intersections, in particular
`Lat.tameSys.integral`, `Lat.tameSys.strong`. -/

variable {C : Type*} [Category* C] [Preadditive C]
  (T S : TameSys C) (P : Pack C)

instance [T.Packs P] [S.Packs P] : (T.inter S).Packs P where
  sum hc h := ⟨Packs.sum hc h.1, Packs.sum hc h.2⟩
  ι hc h := ⟨Packs.ι hc h.1, Packs.ι hc h.2⟩
  π hc h := ⟨Packs.π hc h.1, Packs.π hc h.2⟩
  im h hx he := ⟨Packs.im h hx.1 he.1, Packs.im h hx.2 he.2⟩
  incl h hx he := ⟨Packs.incl h hx.1 he.1, Packs.incl h hx.2 he.2⟩
  proj h hx he := ⟨Packs.proj h hx.1 he.1, Packs.proj h hx.2 he.2⟩

end Inter
end BSD.TameSys

end OAI.NumberTheory.BirchSwinnertonDyer
