module

public import OAI.NumberTheory.BSD.C05.Action.Doubling
public import OAI.NumberTheory.BSD.C05.Env.Ext
public import OAI.NumberTheory.BSD.C05.Grid.Pad.Axes
public import OAI.NumberTheory.BSD.C05.Grid.Ultra.Post

import OAI.NumberTheory.BSD.Cat.Ultra.Exact
import OAI.NumberTheory.BSD.C05.Action.BuildAverage
import OAI.NumberTheory.BSD.C05.Grid.Ultra.Const
import OAI.NumberTheory.BSD.C04.Herm.Norm

/-!
# Doubling with padded families

Abstract part: pass padded doubled systems through an extension, and
through an average removing the drift. For the latter, retention of
splits uses the right-action property of the average, with shifts in
the active tier.

Throughout we can keep the *full* padding factor, though in the
doubled systems we only want splits with padding at the empty face.
So we allow arbitrary padding shapes here. The relevant structure for
splits is simply that in the two tiers the drift index must match,
as must the marker label, independently of the splitting condition
on widths/wall labels.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C05.Action.Doubling.Merge
open ShaFiniteness Stage Label Motion

variable {b ι : Type} {M : MarkAlg}

/-- Change the auxiliary index. -/
abbrev atIndex (x : Vtx b ι) (r : Herm b ℚ) : Vtx b ι := (x.1, r)

variable [Finite b] {i : b ↪ ι}

section
variable (d : Drift b)

/-- Compatibility of shifts at the source and target of an arrow. -/
def Fits (a : Label M b ι) (σ τ : Motion (Herm b ℚ)) : Prop :=
  ∀ r, σ r + d a.mark.wt = τ r

@[implicit_reducible]
def tau (a : Label M b ι) : Motion (Herm b ℚ) :=
  byAdd (d a.mark.wt)

lemma fits_tau (a : Label M b ι) : Fits d a (.id _) (tau d a) := fun _ => rfl

lemma fits_next (a : Label M b ι) (σ : Motion (Herm b ℚ)) :
    Fits d a σ ((tau d a).comp σ) := fun _ => rfl

variable {d} {a c : Label M b ι} {σ τ ρ : Motion (Herm b ℚ)}

lemma Fits.has {x y}
    (hf : Fits d a σ τ) (h : (shape M i 0).Has x a y) (r : Herm b ℚ) :
    (shape M i d).Has (atIndex x (σ r)) a (atIndex y (τ r)) :=
  ⟨h.1, hf r⟩

lemma Fits.mul (hf : Fits d a σ τ) (hg : Fits d c τ ρ) : Fits d (a * c) σ ρ := by
  intro r
  rw [mark_mul, MarkAlg.Lbl.wt_mul, map_add, ← add_assoc, hf, hg]

lemma Fits.congr (hf : Fits d a σ τ) (h : a.mark.wt = c.mark.wt) :
    Fits d c σ τ := by
  intro r
  rw [← h]
  exact hf r

end

variable [Finite ι] {A B : Env} {F : AddFun A.C B.C} [F.Monoidal]
variable (μ : Average (Herm b ℚ) A B F)
variable {d : Drift b} {D : Sheet M i d A.C} (hD : Clone D A.scalars)

include hD in
lemma adm (x : Vtx b ι) :
    μ.P.adm (fun r => D.obj (atIndex x r)) :=
  μ.adm ⟨x.1.delta, fun r => (hD.vol (atIndex x r)).le⟩

def obj (x : Vtx b ι) : B.C.Obj := μ.P.obj (adm μ hD x)

def link (x : Vtx b ι) :
    μ.P.Link (fun r => D.obj (atIndex x r)) (obj μ hD x) :=
  μ.P.root _

def roll (x : Vtx b ι) (σ : Motion (Herm b ℚ)) :
    μ.P.Link (fun r => D.obj (atIndex x (σ r))) (obj μ hD x) :=
  μ.roll σ (link μ hD x)

def map {x y} (a) (h : (shape M i 0).Has x a y) :
    obj μ hD x ⟶ₒ obj μ hD y :=
  (link μ hD x).map (roll μ hD y (tau d a)) (fun r => D.map a ((fits_tau d a).has h r))

lemma rel_tau {x y a} (h : (shape M i 0).Has x a y) :
    (link μ hD x).relHom (roll μ hD y (tau d a))
      (fun r => D.map a ((fits_tau d a).has h r)) (map μ hD a h) :=
  (link μ hD x).rel_map ..

/-- The new arrow is related to the old arrows **for any** compatible
pair of shifts. -/
lemma rel {x y a} (h : (shape M i 0).Has x a y) {σ τ} (hf : Fits d a σ τ) :
    (roll μ hD x σ).relHom (roll μ hD y τ)
      (fun r => D.map a (hf.has h r)) (map μ hD a h) := by
  obtain rfl : τ = (tau d a).comp σ := Motion.ext fun r => (hf r).symm
  unfold roll
  rw [μ.roll_comp]
  exact μ.rel_roll σ (rel_tau μ hD h)

@[implicit_reducible]
def sheet : Sheet M i 0 B.C where
  obj := obj μ hD
  map := map μ hD
  map_one x := by
    have hf : Fits d (1 : Label M b ι) (.id _) (.id _) := by simp [Fits]
    apply (rel μ hD _ hf).congr_eq (roll μ hD x _).rel_id
    exact fun _ => D.map_one _
  map_mul {_ _ _ a c} h g := by
    have f := fits_tau d a
    have k := fits_next d c (tau d a)
    apply (rel μ hD _ (f.mul k)).congr_eq
      ((rel μ hD g k).comp (rel μ hD h f))
    exact fun _ => D.map_mul _ _

lemma clone : Clone (sheet μ hD) B.scalars where
  vol x := μ.vol (link μ hD x) fun r => hD.vol (atIndex x r)
  add {a c e} h {_ _} ha hc he := by
    have f := fits_tau d (ofMark (ι := ι) a)
    apply (rel μ hD he (f.congr h.2.1)).congr_eq
      ((rel μ hD ha f).add (rel μ hD hc (f.congr h.1)))
    exact fun _ => hD.add h _ _ _
  scalar r x h := by
    have hf : Fits d (ofMark (ι := ι) (M.scalar b r)) (.id _) (.id _) := by
      simp [Fits, ofMark]
    apply (rel μ hD h hf).congr_eq (μ.rel_scalar _ r)
    exact fun _ => hD.scalar _ _ _
  pencil {p q} h {x y z w} h₁ h₂ h₃ h₄ := by
    let σ := tau d p
    let τ := tau d q
    have f₁ : Fits d p (.id _) σ := fits_tau d p
    have f₂ : Fits d q (.id _) τ := fits_tau d q
    have f₃ : Fits d q σ (τ.comp σ) := fits_next d q σ
    have f₄ : Fits d p τ (τ.comp σ) := fun _ => add_right_comm ..
    have r := (rel μ hD h₁ f₁).prod (rel μ hD h₂ f₂)
    have s :=
      ((rel μ hD h₃ f₃).comp ((roll μ hD y σ).rel_fst (roll μ hD z τ))).sub
      ((rel μ hD h₄ f₄).comp ((roll μ hD y σ).rel_snd (roll μ hD z τ)))
    have P (r) := hD.pencil h (f₁.has h₁ r) (f₂.has h₂ r) (f₃.has h₃ r) (f₄.has h₄ r)
    exact ⟨r.injective fun r => (P r).1, r.exact s fun r => (P r).2⟩

end OAI.NumberTheory.BSD.C05.Action.Doubling.Merge

/-! ## Families -/

namespace OAI.NumberTheory.BSD.C05.Action.Doubling
open ShaFiniteness Stage

@[expose] public section

structure Slots (Λ : PadShape) (b : Type) where
  vs (e : Edge) :
    Herm (e.src.first b b) ℚ → (Λ.shape e.layer).Vtx → Herm (e.dst.first b b) ℚ → Prop
  ls (e : Edge) :
    WallPos (e.src.first b b) ℚ → (Λ.shape e.layer).Lbl → WallPos (e.dst.first b b) ℚ → Prop

variable {Λ : PadShape} {b : Type} [Finite b] (S : Slots Λ b)

@[reducible]
def fam (M : MarkAlg) (d : Drift b) : FamShape Λ where
  shape t := shape M (t.firstLeft b b) d
  VSplit e x y z := S.vs e x.1 y z.1 ∧ x.2 = z.2
  LSplit e a p c := S.ls e a.wall p c.wall ∧ a.mark = c.mark

def HasClones (M : MarkAlg) (d : Drift b) {A : Env} (Y : Padding Λ A.C) : Prop :=
  ∃ D : Family (fam S M d) Y, ∀ t, Clone (D.tier t) A.scalars

end

variable {Λ : PadShape} {b : Type} [Finite b] {S : Slots Λ b} {M : MarkAlg} {d : Drift b}
variable {A B : Env} {Y : Padding Λ A.C}

section limit
variable {I : Type} {u : Ultrafilter I} (e : A.Ext B u)

lemma limit_reg {ι : Type} {i : b ↪ ι}
    {D : I → Sheet M i d A.C} {D' : Sheet M i d B.C}
    (h : ∀ j, Reg (D j) A.scalars)
    (l : Rep.Link e.P D D') : Reg D' B.scalars where
  add {_ _ _} h' {_ _} h₁ h₂ h₃ :=
    (l.rel_map _ h₃).congr_eq ((l.rel_map _ h₁).add (l.rel_map _ h₂)) fun j =>
      (h j).add h' h₁ h₂ h₃
  scalar r x hx :=
    (l.rel_map _ hx).congr_eq (e.rel_scalar (l.app x) r) fun j => (h j).scalar r x hx
  pencil {_ _} h' {_ _ _ _} h₁ h₂ h₃ h₄ := by
    have p := (l.rel_map _ h₁).prod (l.rel_map _ h₂)
    have q := ((l.rel_map _ h₃).comp ((l.app _).rel_fst (l.app _))).sub
      ((l.rel_map _ h₄).comp ((l.app _).rel_snd (l.app _)))
    have r (j) := (h j).pencil h' h₁ h₂ h₃ h₄
    exact ⟨p.injective fun j => (r j).1, p.exact q fun j => (r j).2⟩

open Filter Topology in
public theorem hasClones_limit (D : I → Family (fam S M d) Y)
    (h : ∀ j t, Reg ((D j).tier t) A.scalars)
    (hv : ∀ t x, Tendsto (fun j => (((D j).tier t).obj x).vol) u (𝓝 x.1.delta)) :
    HasClones S M d (Y.post e.F) := by
  have a (t) (x : Vtx b (t.first b b)) :
      e.P.adm (fun j => ((D j).tier t).obj x) := by
    refine e.ultra.adm ⟨x.1.delta + 1, ?_⟩
    simp only [Pi.one_apply, one_mul]
    exact (hv t x).eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨Z, ⟨l⟩⟩ := Family.exists_link (Y.constLink e) (X := D) a
  exact ⟨Z, fun t => {
    toReg := limit_reg e (fun j => h j t) (l.tier t)
    vol := fun x => tendsto_nhds_unique (e.tendsto_vol ((l.tier t).app x)) (hv t x)
  }⟩

end limit

section merge
open Merge

variable {F : AddFun A.C B.C} [F.Monoidal]
variable (μ : Average (Herm b ℚ) A B F)
variable {D : Family (fam S M d) Y} (hD : ∀ t, Clone (D.tier t) A.scalars)

abbrev X (t : Tier) := sheet μ (hD t)

lemma re_split {e : Edge} {x y z} (s : (fam S M 0).VSplit e x y z) (r : Herm b ℚ) :
    (fam S M d).VSplit e (atIndex x r) y (atIndex z r) :=
  ⟨s.1, rfl⟩

variable (e : Edge) {x : Vtx b (e.src.first b b)}
    {y : (Λ.shape e.layer).Vtx} {z : Vtx b (e.dst.first b b)}

def split (s : (fam S M 0).VSplit e x y z) :
    (X μ hD e.dst).obj z ≅ₒ
      (X μ hD e.src).obj x ⊗ₒ ((Y.post F).layer e.layer).obj y :=
  (link μ (hD e.dst) z).mapIso (μ.right (link μ (hD e.src) x)
    (F.root ((Y.layer e.layer).obj y)))
    (fun r => D.pads.split e (re_split s r))

lemma rel_split (s : (fam S M 0).VSplit e x y z) :
    (link μ (hD e.dst) z).relHom
      (μ.right (link μ (hD e.src) x) (F.root ((Y.layer e.layer).obj y)))
      (fun r => (D.pads.split e (re_split s r)).hom)
      (split μ hD e s).hom :=
  rfl

lemma roll_split (s : (fam S M 0).VSplit e x y z) (σ : Motion (Herm b ℚ)) :
    (roll μ (hD e.dst) z σ).relHom
      (μ.right (roll μ (hD e.src) x σ) (F.root ((Y.layer e.layer).obj y)))
      (fun r => (D.pads.split e (re_split s (σ r))).hom)
      (split μ hD e s).hom := by
  unfold roll
  rw [← μ.roll_right]
  exact μ.rel_roll σ (rel_split μ hD e s)

lemma rel_padSplit {j k l} (s : Λ.VSplit j k l) :
    (F.root ((Y.layer .double).obj l)).relHom
      ((F.root ((Y.layer .single).obj j)).tens (F.root ((Y.layer .single).obj k)))
      (Y.split s).hom ((Y.post F).split s).hom := by
  let X := (Y.layer .single).obj j
  let Z := (Y.layer .single).obj k
  rw [AddFun.Link.relHom_iff]
  change ((F.obj X).id ⊗ₕ (F.obj Z).id ∘ₒ (F.tensIso X Z).hom) ∘ₒ _ = _
  rw [Obj.id_tens_id]
  rfl

def pads : Pads (fam S M 0) (Y.post F) (X μ hD) where
  split e {_ _ _} s := split μ hD e s
  naturality e {x y z _ _ _ a p c} s s' h ha hp hc := by
    let σ := tau d a
    have f : Fits d a (.id _) σ := fits_tau d a
    have k : Fits d c (.id _) σ := by
      intro r
      rw [← h.2]
      exact f r
    have left := (roll_split μ hD e s' σ).comp (rel μ (hD _) hc k)
    have p' : (F.root _).relHom (F.root _) ((Y.layer _).map p hp) (F.map _) :=
      F.root_map _
    have right := (μ.rel_tens (rel μ (hD _) ha f) p').comp (roll_split μ hD e s (.id _))
    exact left.congr_eq right fun r =>
      D.pads.naturality e (re_split s _) (re_split s' _) h (f.has ha r) hp (k.has hc r)
  assoc {x y z _ _ _} s₁ s₂ s₃ s₄ := by
    let l := link μ (hD .lo) x
    let m := F.root ((Y.layer .single).obj y)
    let n := F.root ((Y.layer .single).obj z)
    have left := (μ.rel_assoc l m n).hom.comp
      ((μ.rel_tens (rel_split μ hD _ s₁) n.rel_id).comp (rel_split μ hD _ s₂))
    have right := (μ.rel_tens l.rel_id (rel_padSplit s₄)).comp (rel_split μ hD _ s₃)
    exact left.congr_eq right fun r =>
      D.pads.assoc (re_split s₁ r) (re_split s₂ r) (re_split s₃ r) s₄

include μ hD in
lemma merge_clones : HasClones S M 0 (Y.post F) :=
  ⟨⟨X μ hD, pads μ hD⟩, fun t => clone μ (hD t)⟩

end merge

open Filter in
public theorem HasClones.roll
    (h : HasClones S M d Y)
    (vol : ∀ c : ℝ, 0 < c → ∃ x : A.C.Obj, x.vol = c)
    {u : Ultrafilter ℕ} (hu : (u : Filter ℕ) ≤ atTop)
    (e : A.Ext B u) :
    HasClones S M 0 (Y.post e.F) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨μ⟩ := hasAverage (Herm b ℚ) vol hu e
  exact merge_clones μ hD

end OAI.NumberTheory.BSD.C05.Action.Doubling
