module

public import OAI.NumberTheory.BSD.C06.LexCut.Defs
public import OAI.NumberTheory.BSD.AG.VB.Twist
public import OAI.NumberTheory.BSD.C06.Lex.Basic

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage Filter AG

variable {S : LexChart} {G : Stage} {F : LexMod S G}

structure Loc (F : LexMod S G) where
  arrows (U V : S.Obj) : Filter (F.obj U ⟶ₒ F.obj V)
  actual (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) : pure (F.map U V f) ≤ arrows U V
  pre (U V W) (f : U.vb ⟶ᵥ V.vb) :
    Tendsto (·.comp (F.map U V f)) (arrows V W) (arrows U W)
  post (U V W) (g : V.vb ⟶ᵥ W.vb) :
    Tendsto ((F.map V W g).comp ·) (arrows U V) (arrows U W)
  inj (U V W) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj) :
    arrows U W ≤ (arrows V W).map (·.comp (F.map U V f))
  surj (U V W) {g : V.vb ⟶ᵥ W.vb} (hg : g.Surj) :
    arrows U W ≤ (arrows U V).map ((F.map V W g).comp ·)

namespace Loc

variable (L : F.Loc) {U W : S.Obj}

lemma event_actual {P : (F.obj U ⟶ₒ F.obj W) → Prop}
    (h : ∀ᶠ a in L.arrows U W, P a) (f : U.vb ⟶ᵥ W.vb) :
    P (F.map U W f) :=
  eventually_pure.mp (h.filter_mono (L.actual U W f))

lemma event_id {P : (F.obj U ⟶ₒ F.obj U) → Prop}
    (h : ∀ᶠ a in L.arrows U U, P a) : P (F.obj U).id := by
  rw [← F.map_id]
  exact L.event_actual h _

lemma extend_arrow (V : S.Obj) {f : U.vb ⟶ᵥ V.vb} (hf : f.Inj)
    {P : (F.obj V ⟶ₒ F.obj W) → Prop}
    (h : ∀ᶠ a in L.arrows V W, P a) :
    ∀ᶠ b in L.arrows U W, ∃ a, P a ∧ a.comp (F.map U V f) = b :=
  Eventually.filter_mono (L.inj U V W hf)
    (eventually_map.mpr (h.mono fun a ha => ⟨a,ha,rfl⟩))

lemma lift_arrow (V : S.Obj) {g : V.vb ⟶ᵥ W.vb} (hg : g.Surj)
    {P : (F.obj U ⟶ₒ F.obj V) → Prop}
    (h : ∀ᶠ a in L.arrows U V, P a) :
    ∀ᶠ b in L.arrows U W, ∃ a, P a ∧ (F.map V W g).comp a = b :=
  Eventually.filter_mono (L.surj U V W hg)
    (eventually_map.mpr (h.mono fun a ha => ⟨a,ha,rfl⟩))

variable [G.Full]

private lemma comap_iSup {X Y : G.Obj} (f : X ⟶ₒ Y) {ι : Type*}
    [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {s : ι → Y.Cut} (hs : Monotone s) :
    f.comap (⨆ i, s i) = ⨆ i, f.comap (s i) :=
  tendsto_nhds_unique
    ((f.continuous_comap.tendsto _).comp (tendsto_atTop_iSup hs))
    (tendsto_atTop_iSup (f.comap_mono.comp hs))

def Compatible (T : S.Obj) (A : (F.obj T).Cut) (U) (X : (F.obj U).Cut) : Prop :=
  ∀ᶠ a in L.arrows U T, a.map X ≤ A

variable (T : S.Obj) (A : (F.obj T).Cut)

local instance (U) : Nonempty {X // L.Compatible T A U X} :=
  ⟨⟨⊥,Eventually.of_forall fun a => by simp⟩⟩

local instance (U) : IsDirectedOrder {X // L.Compatible T A U X} :=
  ⟨fun X Y => ⟨⟨X.1 ⊔ Y.1, (X.2.and Y.2).mono fun a h => by
    rw [Obj.Hom.map_sup]; exact sup_le h.1 h.2⟩,
    Subtype.coe_le_coe.mp le_sup_left, Subtype.coe_le_coe.mp le_sup_right⟩⟩

def extObj (U) : (F.obj U).Cut :=
  ⨆ X : {X // L.Compatible T A U X}, X.val

lemma le_extObj {X} (h : L.Compatible T A U X) : X ≤ L.extObj T A U :=
  le_iSup (fun X : {X // L.Compatible T A U X} => X.val) ⟨X,h⟩

private lemma le_comap (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    L.extObj T A U ≤ (F.map U V f).comap (L.extObj T A V) :=
  iSup_le fun X => (Obj.Hom.gc _ _ _).mp (L.le_extObj T A
    (((L.pre U V T f).eventually X.2).mono fun a h => by
      rw [← Obj.Hom.comp_map]; exact h))

@[no_expose] def extend : F.Cut where
  obj := L.extObj T A
  le_comap := L.le_comap T A
  comap_eq_ses U V _ f _ h := by
    refine le_antisymm ?_ (L.le_comap T A U V f)
    rw [extObj, comap_iSup]
    swap; exact fun _ _ h' => h'
    refine iSup_le fun Y => L.le_extObj T A ((L.extend_arrow V (U := U) h.inj Y.2).mono ?_)
    rintro _ ⟨a,ha,rfl⟩
    rw [Obj.Hom.comp_map]
    exact (a.map_mono ((F.map U V f).gc.l_u_le Y.val)).trans ha

theorem extend_obj (h : ∀ᶠ a in L.arrows T T, a.map A ≤ A) :
    (L.extend T A).obj T = A :=
  le_antisymm (iSup_le fun X => by simpa using L.event_id X.2)
    (L.le_extObj T A h)

end Loc

/-- A sequence of twists used to construct `Loc`. -/
structure Twists (F : LexMod S G) where
  L : ℕ → Line S.X
  s : ℕ → Val S.X
  isSection (n) : (L n).Section (s n)
  bijective (n E) : Function.Bijective (F.hom ((isSection n).act E))
  extend {U V : VB S.X} {i : U ⟶ᵥ V} (hi : i.Inj) (W : VB S.X) :
    ∀ᶠ n in atTop, ∀ f : U ⟶ᵥ W.twist (L n), ∃ g : V ⟶ᵥ W.twist (L n), g.comp i = f
  lift {V W : VB S.X} {p : V ⟶ᵥ W} (hp : p.Surj) (U : VB S.X) :
    ∀ᶠ n in atTop, ∀ f : U.twist (-(L n)) ⟶ᵥ W,
      ∃ g : U.twist (-(L n)) ⟶ᵥ V, p.comp g = f

namespace Twists

variable (T : F.Twists)

lemma post_lift {V W : VB S.X} {p : V ⟶ᵥ W} (hp : p.Surj) (U : VB S.X) :
    ∀ᶠ n in atTop, ∀ f : U ⟶ᵥ W.twist (T.L n),
      ∃ g : U ⟶ᵥ V.twist (T.L n), (p.twist (T.L n)).comp g = f := by
  refine (T.lift hp U).mono fun n hn f => ?_
  let u := (U.isoTwistTwist' (neg_add_cancel (T.L n))).trans U.isoTwistZero
  obtain ⟨g,hg⟩ := hn ((f.comp u.hom).untwist)

  refine ⟨(g.twist (T.L n)).comp u.inv,?_⟩
  change ((p.comp g).twist _).comp _ = _
  rw [hg,VB.Hom.twist_untwist]
  change f.comp (u.hom.comp u.inv) = _
  rw [u.hom_inv,VB.Hom.comp_id]

abbrev target (T : F.Twists) (n : ℕ) (V : S.Obj) : S.Obj :=
  .ofVB (V.vb.twist (T.L n))

def iso (n) (V : S.Obj) : F.obj V ≅ₒ F.obj (T.target n V) where
  hom := F.map _ _ ((T.isSection n).act V.vb)
  bijective := by
    let W : S.Obj := .ofVB V.vb
    have e := F.map_comp V W (T.target n V) ((T.isSection n).act V.vb) V.vb.id
    rw [VB.Hom.comp_id] at e
    rw [e]
    exact (T.bijective n V.vb).comp (F.toVB V).bijective

def frac (n) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb.twist (T.L n)) :
    F.obj U ⟶ₒ F.obj V :=
  (T.iso n V).symm.hom.comp (F.map U (T.target n V) f)

section
variable (n : ℕ) (U V W : S.Obj)

lemma frac_iff (f : U.vb ⟶ᵥ V.vb.twist (T.L n)) (b) :
    T.frac n U V f = b ↔
      F.map U (T.target n V) f = (T.iso n V).hom.comp b := by
  constructor
  · rintro rfl
    exact Obj.Hom.ext fun _ => ((T.iso n V).apply_symm_apply _).symm
  · intro h
    rw [frac, h]
    exact Obj.Hom.ext fun _ => (T.iso n V).symm_apply_apply _

lemma frac_actual (f : U.vb ⟶ᵥ V.vb) :
    T.frac n U V (((T.isSection n).act V.vb).comp f) = F.map U V f :=
  (T.frac_iff ..).mpr (F.map_comp U V (T.target n V) _ f)

lemma frac_pre (f : U.vb ⟶ᵥ V.vb) (g : V.vb ⟶ᵥ W.vb.twist (T.L n)) :
    T.frac n U W (g.comp f) = (T.frac n V W g).comp (F.map U V f) := by
  rw [frac,F.map_comp U V]
  rfl

lemma nat (g : V.vb ⟶ᵥ W.vb) :
    (F.map (T.target n V) (T.target n W) (g.twist (T.L n))).comp (T.iso n V).hom =
    (T.iso n W).hom.comp (F.map V W g) := by
  simp only [iso, ← F.map_comp]
  rw [(T.isSection n).act_naturality g]

lemma frac_post (f : U.vb ⟶ᵥ V.vb.twist (T.L n)) (g : V.vb ⟶ᵥ W.vb) :
    T.frac n U W ((g.twist (T.L n)).comp f) = (F.map V W g).comp (T.frac n U V f) := by
  rw [frac_iff, F.map_comp U (T.target n V), (T.frac_iff n U V f _).mp rfl]
  exact congrArg (·.comp (T.frac n U V f)) (T.nat n V W g)

end

def arrows (U V : S.Obj) : Filter (F.obj U ⟶ₒ F.obj V) :=
  atTop.bind fun n => Filter.map (T.frac n U V) ⊤

lemma mem_arrows (U V : S.Obj) (s) :
    s ∈ T.arrows U V ↔ ∀ᶠ n in atTop, ∀ f, T.frac n U V f ∈ s := by
  rw [← eventually_mem_set, arrows,eventually_bind]
  simp only [eventually_map, eventually_top]

def loc : F.Loc where
  arrows := T.arrows
  actual U V f := by
    intro s h
    obtain ⟨n,hn⟩ := ((T.mem_arrows ..).mp h).exists
    rw [mem_pure, ← T.frac_actual n U V f]
    exact hn _
  pre U V W f := by
    intro s h
    rw [mem_map,T.mem_arrows]
    refine ((T.mem_arrows ..).mp h).mono fun n hn g => ?_
    rw [Set.mem_preimage, ← T.frac_pre]
    exact hn _
  post U V W g := by
    intro s h
    rw [mem_map,T.mem_arrows]
    refine ((T.mem_arrows ..).mp h).mono fun n hn f => ?_
    rw [Set.mem_preimage, ← T.frac_post]
    exact hn _
  inj U V W f hf := by
    intro s h
    rw [mem_map,T.mem_arrows] at h
    rw [T.mem_arrows]
    filter_upwards [h,T.extend hf W.vb] with n hn he a
    obtain ⟨g,rfl⟩ := he a
    rw [T.frac_pre n U V]
    exact hn g
  surj U V W g hg := by
    intro s h
    rw [mem_map,T.mem_arrows] at h
    rw [T.mem_arrows]
    filter_upwards [h,T.post_lift hg U.vb] with n hn he b
    obtain ⟨f,rfl⟩ := he b
    rw [T.frac_post n U V]
    exact hn f

lemma eventually_loc (U V : S.Obj) (P : (F.obj U ⟶ₒ F.obj V) → Prop) :
    (∀ᶠ a in T.loc.arrows U V, P a) ↔ ∀ᶠ n in atTop, ∀ f, P (T.frac n U V f) :=
  T.mem_arrows U V {a | P a}

end Twists
end OAI.NumberTheory.BSD.LexMod
