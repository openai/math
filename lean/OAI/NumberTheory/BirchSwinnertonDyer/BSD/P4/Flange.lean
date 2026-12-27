module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Panel.Leaves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rec.Scan

/-! # Reading sufficiently high residue panels -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open Category Preadditive



namespace BSD.P4.Rec
open Rect SharedCat

section
variable {C : Type*} [Category* C] [Preadditive C]

/-- Splitting across the union of a split filtration, given lifts at all stages. -/
lemma split_colim {F : ℝ ⥤ C} {c : Cocone F} (h : IsColimit c)
    (s : ∀ {a b : ℝ} (f : a ⟶ b), ∃ g, F.map f ≫ g = 𝟙 _)
    {X} (f : X ⟶ c.pt)
    (w : ∀ a, ∃ g, g ≫ f = c.ι.app a) :
    ∃ g, g ≫ f = 𝟙 _ := by
  let L (a) := {g // g ≫ f = c.ι.app a}
  have step {a b : ℝ} (e : a ⟶ b) (u : L a) :
      ∃ v : L b, F.map e ≫ v.val = u.val := by
    obtain ⟨p,q⟩ := s e
    obtain ⟨g,r⟩ := w b
    refine ⟨⟨g + p ≫ (u.val - F.map e ≫ g), ?_⟩, ?_⟩
    · rw [add_comp, r, assoc, sub_comp, u.prop, assoc, r, c.w, sub_self, comp_zero, add_zero]
    · dsimp
      rw [comp_add, ← assoc, q, id_comp, add_sub_cancel]
  choose up e using @step
  let arrow (m n : ℕ) (k : m ≤ n) : (m : ℝ) ⟶ n := homOfLE (by exact_mod_cast k)
  let u (n : ℕ) : L n :=
    Nat.rec (motive := fun n => L n) ⟨_,(w _).choose_spec⟩
      (fun n => up (arrow n (n+1) (Nat.le_succ _))) n
  have uc (m n : ℕ) (k : m ≤ n) : F.map (arrow m n k) ≫ (u n).val = (u m).val := by
    induction n, k using Nat.le_induction with
    | base =>
      rw [show arrow m m le_rfl = 𝟙 _ from rfl, F.map_id, id_comp]
    | succ n k ih =>
      have d : F.map (arrow n (n+1) (Nat.le_succ _)) ≫ (u (n+1)).val = (u n).val := e _ _
      rw [show arrow m _ (k.trans (Nat.le_succ _)) = arrow m n k ≫ arrow n _ (Nat.le_succ _) from rfl,
        F.map_comp, assoc, d, ih]
  let v (a : ℝ) := F.map (homOfLE (Nat.le_ceil a)) ≫ (u ⌈a⌉₊).val
  let d : Cocone F := Cocone.mk _ {
    app := v
    naturality a b g := by
      change F.map g ≫ v b = v a ≫ 𝟙 _
      dsimp only [v]
      rw [comp_id, ← uc ⌈a⌉₊ ⌈b⌉₊ (Nat.ceil_mono g.le),
        ← F.map_comp_assoc, ← F.map_comp_assoc]
      rfl
  }
  refine ⟨h.desc d, h.hom_ext (fun a => ?_)⟩
  rw [h.fac_assoc, comp_id]
  change (_ ≫ (u _).val) ≫ f = _
  rw [assoc, (u _).prop, c.w]
end

end BSD.P4.Rec

namespace BSD.P4.Rect.Panel

open SharedCat Rec
universe v
variable {C : Type*} [Category.{v} C]

namespace Roll
variable [Preadditive C] {P : Panel C} (S : P.Roll) {a b c : ℝ}

def shave (a b : ℝ) : S.obj a ⟶ S.obj a :=
  S.jump a b ≫ S.jump b a

variable {I : Slab}

@[reassoc] lemma shave_get (h : a ≤ I.lo) (k : b ≤ I.lo) :
    S.shave a b ≫ S.get h = S.get h := by
  rw [shave, assoc, jump_get _ h k, jump_get _ k h]

@[reassoc] lemma shave_get_low (h : a ≤ I.lo) (k : I.hi ≤ b) :
    S.shave a b ≫ S.get h = 0 := by
  rw [shave, assoc, jump_get_zero _ h k, comp_zero]

@[reassoc] lemma shave_id (h : b ≤ a) : S.shave a b = 𝟙 _ := by
  rw [shave, jump_jump S h, jump_self]

@[reassoc] lemma shave_shave (a b c) :
    S.shave a b ≫ S.shave a c = S.shave a (max b c) := by
  apply S.cut_ext c
  · intro i h k
    rw [assoc, shave_get_low _ h k, comp_zero, shave_get_low _ h (k.trans (le_max_right ..))]
  rcases le_total c b with e | e
  · rw [max_eq_left e]
    intro i h k
    rw [assoc, shave_get _ h k]
  · rw [max_eq_right e]
    intro i h k
    rw [assoc, shave_get _ h k, shave_get _ h (e.trans k)]

lemma shave_band (h : a ≤ I.lo) (k : I.lo ≤ I.hi) :
    S.shave a I.lo - S.shave a I.hi = S.get h ≫ S.put a I := by
  have e := S.total k
  have d := congrArg (fun f => S.jump a I.lo ≫ f ≫ S.jump I.lo a) e
  rw [add_comp, comp_add, assoc, put_jump _ le_rfl, tip, jump_get_assoc _ le_rfl h,
    assoc, jump_jump _ k, jump_toss_assoc _ _ k, id_comp] at d
  exact sub_eq_of_eq_add d.symm

end Roll

variable [Abelian C] (P : Panel C)
variable {a b c : ℝ} {I : Slab}
attribute [local instance_reducible] IP.const PIP.const

def trim (a) : Trim (P.V a) where
  tail b := Pro.const.map (P.E.shave a b)
  meet b c := by rw [← Functor.map_comp, P.E.shave_shave]

lemma trim_tail (a b) :
    (P.trim a).tail b = P.vJump a b ≫ P.vJump b a :=
  Pro.const.map_comp ..

@[reassoc] lemma trim_get (h : a ≤ I.lo) (k : b ≤ I.lo) :
    (P.trim a).tail b ≫ P.vGet h = P.vGet h := by
  change Pro.const.map (P.E.shave a b) ≫ _ = _
  rw [vGet, ← Functor.map_comp, Roll.shave_get _ h k]

@[reassoc] lemma trim_get_low (h : a ≤ I.lo) (k : I.hi ≤ b) :
    (P.trim a).tail b ≫ P.vGet h = 0 := by
  change Pro.const.map (P.E.shave a b) ≫ _ = _
  rw [vGet, ← Functor.map_comp, Roll.shave_get_low _ h k, Functor.map_zero]

lemma trim_band (h : a ≤ I.lo) (k : I.lo ≤ I.hi) :
    (P.trim a).band I.lo I.hi = P.vGet h ≫ P.vPut a I := by
  change Pro.const.map _ - Pro.const.map _ = _
  rw [← Functor.map_sub, P.E.shave_band h k, Functor.map_comp]

@[reassoc] lemma vPut_vGet (h : a ≤ I.lo) :
    P.vPut a I ≫ P.vGet h = 𝟙 _ := by
  rw [vPut, vGet, ← Functor.map_comp, P.E.put_get_id]
  exact Pro.const.map_id (P.ip.K I)

@[reassoc] lemma inc_trim (a b) :
    P.inc a ≫ (P.trim a).tail b = P.inc a := by
  rw [trim_tail, inc_jump_assoc, inc_jump]

lemma vGet_invisible {Z} (z : Z ⟶ P.V a)
    (w : ∀ b, z ≫ (P.trim a).tail b = z) (h : a ≤ I.lo) :
    z ≫ P.vGet h = 0 := by
  rw [← w I.hi, assoc, trim_get_low _ h le_rfl, comp_zero]

def trimGerm (a) : (P.trim a).Germ P.Germ where
  j := P.inc a
  mono := inferInstance
  high := P.inc_trim a
  universal z w :=
    ⟨_,P.lift_inc z ((P.reduce_zero_iff z).mpr (P.vGet_invisible z w))⟩

lemma trim_separated {X} (z : Pro.const.obj X ⟶ P.V a)
    (w : ∀ b, z ≫ (P.trim a).tail b = z) : z = 0 := by
  obtain ⟨z,rfl⟩ := Pro.const.map_surjective z
  rw [← Functor.map_zero Pro.const]
  apply congrArg
  apply P.E.ext
  intro i h
  rw [zero_comp]
  apply Pro.const.map_injective
  rw [Functor.map_comp, Functor.map_zero]
  exact P.vGet_invisible _ w h

end BSD.P4.Rect.Panel

namespace BSD.P4.Rec

open SharedCat Rect
universe v
variable {C : Type*} [Category.{v} C] [Abelian C]

attribute [local instance_reducible] IP.const PIP.const

/-- Sparse panel readings admitting test lifts on the nose. -/
structure Flange (X : IP C) where
  panel : Panel C
  read (i : Slab) : X ⟶ panel.ip.K i
  proj {i j : Slab} (h : i ≤ j) :
    read i ≫ panel.ip.proj h = read j
  sparse {Z} (z : Ind.yoneda.obj Z ⟶ X) :
    ∃ b, ∀ i : Slab, b ≤ i.lo → z ≫ read i = 0
  bare (i) : ∃ z : panel.ip.K i ⟶ X,
    z ≫ read i = 𝟙 _ ∧ ∀ j : Slab, i.hi ≤ j.lo → z ≫ read j = 0

namespace Flange
attribute [reassoc] proj

variable {X Y : IP C} (F : Flange X) (G : Flange Y)
variable {i j : Slab} {a b c : ℝ}

def packet (a) : F.panel.ip.Packet a X where
  row _ := F.read _
  narrow _ := F.proj

lemma packet_sparse (a) : (F.packet a).Sparse := by
  intro _ z
  obtain ⟨b,h⟩ := F.sparse z
  exact ⟨b,fun {_} _ => h _⟩

def hose (a) : X ⟶ F.panel.E.obj a :=
  (F.packet a).into (F.packet_sparse a)

@[reassoc] lemma hose_get (h : a ≤ i.lo) :
    F.hose a ≫ F.panel.E.get h = F.read i :=
  (F.packet a).into_get ..

@[reassoc] lemma hose_jump (h : a ≤ b) :
    F.hose a ≫ F.panel.E.jump a b = F.hose b := by
  apply F.panel.E.ext
  intro i k
  rw [assoc, F.panel.E.jump_get k (h.trans k), hose_get, hose_get]

lemma hose_put {Z} (z : Z ⟶ X) (a b : ℝ)
    (h : ∀ j : Slab, b ≤ j.lo → z ≫ F.read j = 0) :
    z ≫ F.hose a = z ≫ F.read ⟨a,b⟩ ≫ F.panel.E.put a _ := by
  have k : ((F.packet a).pre z).Below b := fun {_} _ => h _
  apply F.panel.E.ext
  intro i e
  rw [assoc, hose_get, ← assoc, assoc (_ ≫ _) _ _, F.panel.E.put_get]
  exact (k.one e).symm

lemma hose_split (a) : ∃ g, g ≫ F.hose a = 𝟙 _ := by
  refine split_colim (F.panel.eColim a)
    (fun {u v} f => ⟨_,F.panel.ip.pad_proj (I:=⟨a,v⟩) (J:=⟨a,u⟩) ⟨le_rfl,f.le⟩⟩) _ (fun b => ?_)
  obtain ⟨z,h,k⟩ := F.bare ⟨a,b⟩
  refine ⟨z,?_⟩
  rw [F.hose_put z a b k, reassoc_of% h]
  rfl

@[instance_reducible] def scan (a : ℝ) :
    Scan (Pro.const.obj X) F.panel.Germ where
  A := F.panel.V a
  toTrim := F.panel.trim a
  germ := F.panel.trimGerm a
  p := Pro.const.map (F.hose a)
  section_ := by
    obtain ⟨g,h⟩ := F.hose_split a
    exact ⟨Pro.const.map g,by rw [← Functor.map_comp, h]; exact Pro.const.map_id _⟩

lemma separated (a) (Z : IP C) :
    (F.scan a).SeparatedOn (Pro.const.obj Z) :=
  F.panel.trim_separated

abbrev vRead (i) : Pro.const.obj X ⟶ PIP.const.obj (F.panel.K i) :=
  Pro.const.map (F.read i)

lemma scan_band (h : a ≤ i.lo) (k : i.lo ≤ i.hi) :
    (F.scan a).band i.lo i.hi = F.panel.vGet h ≫ F.panel.vPut a i :=
  F.panel.trim_band h k

@[reassoc] lemma scan_get (h : a ≤ i.lo) :
    (F.scan a).p ≫ F.panel.vGet h = F.vRead i :=
  (Pro.const.map_comp ..).symm.trans (congrArg _ (F.hose_get h))

@[reassoc] lemma p_band (h : a ≤ i.lo) (k : i.lo ≤ i.hi) :
    (F.scan a).p ≫ (F.scan a).band i.lo i.hi =
      F.vRead i ≫ F.panel.vPut a i := by
  rw [scan_band _ h k, scan_get_assoc]

@[reassoc] lemma scan_jump (h : a ≤ b) :
    (F.scan a).p ≫ F.panel.vJump a b = (F.scan b).p :=
  (Pro.const.map_comp ..).symm.trans (congrArg _ (F.hose_jump h))

lemma scan_band_iff {Z} (x : Z ⟶ Pro.const.obj X)
    (h : a ≤ i.lo) (k : i.lo ≤ i.hi) :
    x ≫ (F.scan a).p ≫ (F.scan a).band i.lo i.hi = 0 ↔ x ≫ F.vRead i = 0 := by
  rw [p_band _ h k, ← assoc]
  constructor
  · intro e
    rw [← comp_id (x ≫ _), ← F.panel.vPut_vGet h, ← assoc, e, zero_comp]
  · intro e
    rw [e, zero_comp]

/-- Finite-band factorization implies full propagation in PIP. -/
lemma gain {o d D : ℝ} (hd : d ≤ D) (ha : a ≤ o-D) (hb : b ≤ o)
    (f : X ⟶ Y) (g : ∀ j : Slab, o ≤ j.lo → j.lo ≤ j.hi →
      ∃ u, f ≫ G.read j = F.read ⟨j.lo-D,j.hi-d⟩ ≫ u) :
    (F.scan a).Gain (G.scan b) (Pro.const.map f) o d D := by
  refine Scan.Narrow.gain ?_ hd (G.separated b X)
  intro t u h k Z x e
  have w := (F.scan_band_iff (i:=⟨t-D,u-d⟩) x (ha.trans (sub_le_sub h le_rfl)) (sub_le_sub k hd)).mp e
  rw [← assoc, G.scan_band_iff (i:=⟨t,u⟩) _ (hb.trans h) k, assoc]
  obtain ⟨_,q⟩ := g ⟨t,u⟩ h k
  rw [vRead, ← Functor.map_comp, q, Functor.map_comp, ← assoc, w, zero_comp]

lemma link {u v o d D : ℝ} {f : Pro.const.obj X ⟶ Pro.const.obj Y} {g}
    (gain : (F.scan a).Gain (G.scan b) f o d D)
    (au : a ≤ u) (bv : b ≤ v)
    (m : F.panel.V u ⟶ G.panel.V v)
    (fm : f ≫ (G.scan v).p = (F.scan u).p ≫ m)
    (gm : g ≫ G.panel.inc v = F.panel.inc u ≫ m) :
    (F.scan a).Link (G.scan b) f g := by
  refine gain.link_of_sync_lift ⟨v,?_⟩
  change ((F.panel.inc a ≫ _) ≫ f) ≫ _ ≫ (G.panel.trim _).tail _ = g ≫ G.panel.inc b
  simp only [assoc]
  rw [Panel.trim_tail, G.scan_jump_assoc bv, reassoc_of% fm,
    ← F.scan_jump au, assoc, Scan.lift_p_assoc,
    Panel.inc_jump_assoc, ← reassoc_of% gm, Panel.inc_jump]

end Flange
end BSD.P4.Rec

end OAI.NumberTheory.BirchSwinnertonDyer
