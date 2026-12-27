module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction

/-!
# Zones: ordinary test regions

`WZone` extends the key syntax with non-uniform pins. This makes
it easy to refer to a piece, e.g., when splitting a cut by colors.

* `z ≤ z'`: a single region refinement (e.g., shrink an edge).
* `z.Fits k`: captured by this key up to changing pin duration.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4
open P2 P3 SharedCat

variable {I J : Type}

inductive WZone (I : Type)
  | glob
  | edge (i j : I) (e : Cut Seam)
  | pin (i : I) (v : Place ℚ) (q : Cut Pole)

def WKey.zone : WKey I → WZone I
  | glob => .glob
  | edge i j e => .edge i j e
  | pin i v s => .pin i v (duration v s)

namespace WZone

/-- Region refinement. -/
inductive Under : WZone I → WZone I → Prop
  | glob {z} : Under z glob
  | edge {i j e e'} : e ≤ e' → Under (edge i j e) (edge i j e')
  | edgeRev {i j e e'} : revCut e ≤ e' → Under (edge i j e) (edge j i e')
  | pin {i v q q'} : q ≤ q' → Under (pin i v q) (pin i v q')

variable {z z' z'' : WZone I}

lemma revCut_mono : Monotone (revCut : Cut Seam → _) :=
  fun x _ h => SeamFlip.rev.monotone' (show (x : Seam) ≤ _ from h)

lemma Under.trans (h : z.Under z') (h' : z'.Under z'') : z.Under z'' := by
  cases h' with
  | glob => exact .glob
  | edge h' =>
    cases h with
    | edge h => exact .edge (h.trans h')
    | edgeRev h => exact .edgeRev (h.trans h')
  | edgeRev h' =>
    cases h with
    | edge h => exact .edgeRev ((revCut_mono h).trans h')
    | edgeRev h => exact .edge (by simpa using (revCut_mono h).trans h')
  | pin h' =>
    cases h with
    | pin h => exact .pin (h.trans h')

instance : Preorder (WZone I) where
  le := Under
  le_refl z := by
    cases z with
    | glob => exact .glob
    | edge => exact .edge le_rfl
    | pin => exact .pin le_rfl
  le_trans _ _ _ := Under.trans

def cuts : WZone I → List (Cut (TT I))
  | glob => []
  | edge i j e => [LegTwist.edgeCut i j e]
  | pin i _ q => [LegTwist.pinCut i q]

def scuts (p : Nat.Primes) : WZone I → List (Cut (STw p I))
  | glob => []
  | edge i j e => [LegTwist.edgeCut i j e]
  | pin i _ q => [STw.ordPin p i q]

def Labels : WZone I → (I → GQ) → Prop
  | glob, _ => True
  | edge i j e, g => ∃ t : ℝ, 0 < (e : Seam) ⟨t, g i / g j⟩
  | pin i v q, g => 0 < (q : Pole) (.inl ((g i • PlaceOver.origin v).val))

def WFAt (z : WZone I) (p : Nat.Primes) : Prop :=
  match z with
  | glob => True
  | edge i j e => i ≠ j ∧ (e : Seam).Compact
  | pin _ v q => v ≠ .finite (ratPlace p) ∧ ∃ s, q ≤ WKey.duration v s

def reaxis (σ : I → J) : WZone I → WZone J
  | glob => glob
  | edge i j e => edge (σ i) (σ j) e
  | pin i v q => pin (σ i) v q

def Fits (z : WZone I) (k : WKey I) : Prop :=
  ∃ s, z ≤ (k.withPin s).zone

variable (i j : I) (e : Cut Seam) (v : Place ℚ) (q : Cut Pole)
  (g : I → GQ) (p : Nat.Primes) (σ : I → J)

@[simp] lemma cuts_glob : (glob : WZone I).cuts = [] := rfl
@[simp] lemma cuts_edge : (edge i j e).cuts = [LegTwist.edgeCut i j e] := rfl
@[simp] lemma cuts_pin : (pin i v q).cuts = [LegTwist.pinCut i q] := rfl

@[simp] lemma scuts_glob : (glob : WZone I).scuts p = [] := rfl
@[simp] lemma scuts_edge : (edge i j e).scuts p = [LegTwist.edgeCut i j e] := rfl
@[simp] lemma scuts_pin : (pin i v q).scuts p = [STw.ordPin p i q] := rfl

lemma scuts_eq (z : WZone I) :
    z.scuts p = z.cuts.map (TMap.ofHom (STw.ofTT p)).cut := by
  cases z <;> simp [STw.ofTT_cut_pinCut, STw.ofTT_cut_edgeCut]

@[simp] lemma labels_glob : glob.Labels g := trivial
@[simp] lemma labels_edge : (edge i j e).Labels g ↔ ∃ t : ℝ, 0 < (e : Seam) ⟨t, g i / g j⟩ :=
  Iff.rfl
@[simp] lemma labels_pin : (pin i v q).Labels g ↔
    0 < (q : Pole) (.inl ((g i • PlaceOver.origin v).val)) := Iff.rfl

@[simp] lemma wfAt_glob : (glob : WZone I).WFAt p := trivial
@[simp] lemma wfAt_edge : (edge i j e).WFAt p ↔ i ≠ j ∧ (e : Seam).Compact := Iff.rfl
@[simp] lemma wfAt_pin : (pin i v q).WFAt p ↔
    v ≠ .finite (ratPlace p) ∧ ∃ s, q ≤ WKey.duration v s := Iff.rfl

@[simp] lemma reaxis_glob : glob.reaxis σ = glob := rfl
@[simp] lemma reaxis_edge : (edge i j e).reaxis σ = edge (σ i) (σ j) e := rfl
@[simp] lemma reaxis_pin : (pin i v q).reaxis σ = pin (σ i) v q := rfl

@[simp] lemma labels_reaxis (g : J → GQ) :
    (z.reaxis σ).Labels g ↔ z.Labels (g ∘ σ) := by cases z <;> rfl

@[simp] lemma le_glob : z ≤ glob := Under.glob

lemma edge_mono : Monotone (edge i j) := fun _ _ => Under.edge
lemma pin_mono : Monotone (pin i v) := fun _ _ => Under.pin

lemma reaxis_mono : Monotone (reaxis σ) := by
  intro _ _ h
  cases h with
  | glob => exact Under.glob
  | edge h => exact Under.edge h
  | edgeRev h => exact Under.edgeRev h
  | pin h => exact Under.pin h

lemma cuts_mono (h : z ≤ z') : ∀ c ∈ z'.cuts, ∃ b ∈ z.cuts, b ≤ c := by
  cases h with
  | glob => simp
  | @edge i j d _ h =>
    simp only [cuts_edge, List.mem_singleton]
    rintro _ rfl
    exact ⟨_,rfl,(LegTwist.pair i j).monotone' (show (d : Seam) ≤ _ from h)⟩
  | @edgeRev i j d _ h =>
    simp only [cuts_edge, List.mem_singleton]
    rintro _ rfl
    refine ⟨_,rfl,?_⟩
    rw [← LegTwist.edgeCut_rev j i d]
    exact (LegTwist.pair j i).monotone' (show (revCut d : Seam) ≤ _ from h)
  | @pin i _ u _ h =>
    simp only [cuts_pin, List.mem_singleton]
    rintro _ rfl
    exact ⟨_,rfl,(LegTwist.unary i).monotone' (show (u : Pole) ≤ _ from h)⟩

lemma scuts_mono (h : z ≤ z') : ∀ c ∈ z'.scuts p, ∃ b ∈ z.scuts p, b ≤ c := by
  rw [scuts_eq, scuts_eq]
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨b,hb,hle⟩ := cuts_mono h a ha
  exact ⟨_,List.mem_map_of_mem hb,(TMap.ofHom (STw.ofTT p)).cut.monotone' hle⟩

variable {g p}

lemma Labels.mono (hz : z.Labels g) (h : z ≤ z') : z'.Labels g := by
  cases h with
  | glob => trivial
  | edge h =>
    obtain ⟨t,ht⟩ := hz
    exact ⟨t,ht.trans_le (h _)⟩
  | @edgeRev i j d _ h =>
    have hr : (WKey.edge i j d).Labels g := hz
    obtain ⟨t,ht⟩ := hr.rev
    exact ⟨t,ht.trans_le (h _)⟩
  | pin h => exact lt_of_lt_of_le hz (h _)

lemma compact_of_le {d e : Cut Seam} (he : (e : Seam).Compact) (h : d ≤ e) :
    (d : Seam).Compact := by
  obtain ⟨b,hb⟩ := he
  refine ⟨b, fun z hz => hb z ?_⟩
  exact ((lt_of_le_of_ne (show 0 ≤ (d : Seam) z from d.2 z) (Ne.symm hz)).trans_le (h z)).ne'

lemma WFAt.of_le (hz' : z'.WFAt p) (h : z ≤ z') (h' : z' ≠ glob) : z.WFAt p := by
  cases h with
  | glob => contradiction
  | edge h => exact ⟨hz'.1, compact_of_le hz'.2 h⟩
  | @edgeRev i j d _ h =>
    have hr : (WKey.edge i j d).rev.WF := ⟨hz'.1, compact_of_le hz'.2 h⟩
    exact (WKey.wf_rev ..).mp hr
  | pin h =>
    obtain ⟨hne,s,hs⟩ := hz'
    exact ⟨hne,s,h.trans hs⟩

end WZone

namespace WKey

variable (k : WKey I) (p : Nat.Primes) (g : I → GQ)
  (i j : I) (e : Cut Seam) (v : Place ℚ) (s : Cut ℝ)

@[simp] lemma zone_glob : (glob : WKey I).zone = .glob := rfl
@[simp] lemma zone_edge : (edge i j e).zone = .edge i j e := rfl
@[simp] lemma zone_pin : (pin i v s).zone = .pin i v (duration v s) := rfl

@[simp] lemma zone_eq_glob : k.zone = .glob ↔ k = glob := by cases k <;> simp

@[simp] lemma cuts_zone : k.zone.cuts = k.cuts := by cases k <;> rfl
@[simp] lemma scuts_zone : k.zone.scuts p = k.scuts p := by cases k <;> rfl

lemma duration_on (w : PlaceOver v) :
    (duration v s : Pole) (.inl w.val) = s := by
  change (_ : ℝ) * (Label.baseSet v).indicator _ _ = _
  rw [Set.indicator_of_mem (show (.inl w.val) ∈ Label.baseSet v from ⟨_,w.property,rfl⟩)]
  exact mul_one _

@[simp] lemma labels_zone : k.zone.Labels g ↔ k.Labels g := by
  cases k with
  | glob | edge => rfl
  | pin => rw [zone_pin, WZone.labels_pin, labels_pin, duration_on]

@[simp] lemma wfAt_zone : k.zone.WFAt p ↔ k.WFAt p := by
  cases k with
  | glob | edge => simp
  | pin i v s =>
    rw [zone_pin, WZone.wfAt_pin, wfAt_pin]
    exact ⟨And.left, fun hn => ⟨hn,s,le_rfl⟩⟩

@[simp] lemma reaxis_zone (σ : I → J) : k.zone.reaxis σ = (k.reaxis σ).zone := by
  cases k <;> rfl

lemma zone_le_rev : k.zone ≤ k.rev.zone := by
  cases k with
  | glob | pin => exact le_rfl
  | edge => exact WZone.Under.edgeRev le_rfl

lemma withPin_zone_mono : Monotone (fun t => (k.withPin t).zone) := by
  intro s t h
  cases k with
  | glob | edge => exact le_rfl
  | pin => exact WZone.Under.pin (duration_mono _ h)

@[simp] lemma withPin_eq_glob : k.withPin s = glob ↔ k = glob := by cases k <;> simp

end WKey

namespace WZone

variable {z z' : WZone I} {k : WKey I}

lemma fits_of_le (h : z ≤ k.zone) : z.Fits k := by
  obtain ⟨s,e⟩ := k.exists_withPin
  exact ⟨s,by rwa [e]⟩

@[simp] lemma fits_zone (k : WKey I) : k.zone.Fits k := fits_of_le le_rfl

@[simp] lemma fits_glob : z.Fits .glob := fits_of_le le_glob

@[simp] lemma fits_withPin (s : Cut ℝ) : z.Fits (k.withPin s) ↔ z.Fits k := by
  simp [Fits]

lemma Fits.of_le (hz' : z'.Fits k) (h : z ≤ z') : z.Fits k :=
  hz'.imp fun _ hs => le_trans h hs

lemma Fits.rev (hz : z.Fits k) : z.Fits k.rev := by
  obtain ⟨s,hs⟩ := hz
  refine ⟨s, ?_⟩
  rw [← WKey.rev_withPin]
  exact le_trans hs (WKey.zone_le_rev _)

@[simp] lemma fits_rev : z.Fits k.rev ↔ z.Fits k :=
  ⟨fun h => by have := h.rev; rwa [WKey.rev_rev] at this, Fits.rev⟩

lemma Fits.wfAt {p : Nat.Primes} (hz : z.Fits k) (hk : k.WFAt p) (hne : k ≠ .glob) :
    z.WFAt p := by
  obtain ⟨s,hs⟩ := hz
  exact ((WKey.wfAt_zone ..).mpr (hk.withPin s)).of_le hs (by simpa)

lemma Fits.reaxis (hz : z.Fits k) (σ : I → J) :
    (z.reaxis σ).Fits (k.reaxis σ) := by
  obtain ⟨s,hs⟩ := hz
  exact ⟨s,by simpa using reaxis_mono σ hs⟩

end WZone

end BSD.P4

/-!
# Constant matrix tests

`f.Steady p n r g` says the zone fits all keys and the
matrices mod p^n of every constituent at tuple `g`
agree with their values at **all** positive labels of `r`.
No need to assume `g` is itself a positive label.
-/


namespace BSD.P4
open P2 SharedCat

variable {I J : Type} {x y z u v : Wrd I}
variable {p : Nat.Primes} {n m : ℕ}
variable {r s : WZone I} {g h : I → GQ}

namespace WAtom

structure Steady (a : WAtom x y) (p : Nat.Primes) (n : ℕ) (r : WZone I) (g : I → GQ) :
    Prop where
  fits : r.Fits a.key
  eq (h : I → GQ) : r.Labels h →
    a.testMat p n (a.key.label h) = a.testMat p n (a.key.label g)

variable {a : WAtom x y}

lemma steady_glob (hk : a.key = .glob) : a.Steady p n r g :=
  ⟨by simp [hk], by simp [hk]⟩

lemma Steady.of_le (ha : a.Steady p n r g) (hle : s ≤ r) :
    a.Steady p n s g :=
  ⟨ha.fits.of_le hle, fun h hh => ha.eq h (hh.mono hle)⟩

lemma Steady.change (ha : a.Steady p n r g) (hh : r.Labels h) :
    a.Steady p n r h :=
  ⟨ha.fits, fun _ hh' => (ha.eq _ hh').trans (ha.eq _ hh).symm⟩

lemma Steady.weaken (ha : a.Steady p n r g) (hle : m ≤ n) :
    a.Steady p m r g :=
  ⟨ha.fits, fun h hh => by
    rw [← testMat_cast _ _ _ hle, ha.eq h hh, testMat_cast _ _ _ hle]⟩

lemma Steady.left (ha : a.Steady p n r g) (w : Wrd I) :
    (a.left w).Steady p n r g :=
  ⟨ha.fits, fun h hh => by simp [ha.eq h hh]⟩

lemma Steady.right (ha : a.Steady p n r g) (w : Wrd I) :
    (a.right w).Steady p n r g :=
  ⟨ha.fits, fun h hh => by simp [ha.eq h hh]⟩

lemma Steady.reaxis {σ : I → J} {g : J → GQ} (ha : a.Steady p n r (g ∘ σ)) :
    (a.reaxis σ).Steady p n (r.reaxis σ) g :=
  ⟨ha.fits.reaxis σ, fun h hh => by
    simpa using ha.eq (h ∘ σ) (by simpa using hh)⟩

end WAtom

namespace WOp

def Steady (f : WOp x y) (p : Nat.Primes) (n : ℕ) (r : WZone I) (g : I → GQ) : Prop :=
  f.All (fun a => a.Steady p n r g)

@[simp] lemma steady_atom (a : WAtom x y) :
    (atom a).Steady p n r g ↔ a.Steady p n r g := Iff.rfl

@[simp] lemma steady_id : (id x).Steady p n r g := trivial

@[simp] lemma steady_comp (f : WOp x y) (k : WOp y z) :
    (f.comp k).Steady p n r g ↔ f.Steady p n r g ∧ k.Steady p n r g := Iff.rfl

variable {f : WOp x y} {k : WOp y z} {l : WOp u v}

lemma Single.steady_glob (hf : f.Single .glob) : f.Steady p n r g := by
  simp [Single] at hf
  rw [← all_keys] at hf
  exact hf.imp fun _ hk => WAtom.steady_glob hk

lemma Single.fits {t : WKey I} (hf : f.Single t) (hr : r.Fits t) :
    ∀ k ∈ f.keys, r.Fits k := by
  intro k hk
  rcases hf k hk with rfl|rfl|rfl <;> simp [hr]

namespace Steady

lemma comp (hf : f.Steady p n r g) (hk : k.Steady p n r g) :
    (f.comp k).Steady p n r g :=
  (steady_comp ..).mpr ⟨hf,hk⟩

lemma fits (hf : f.Steady p n r g) : ∀ k ∈ f.keys, r.Fits k := by
  rw [← all_keys]
  exact All.imp hf fun _ ha => ha.fits

lemma eq (hf : f.Steady p n r g) (hh : r.Labels h) :
    f.testMat p n h = f.testMat p n g := by
  induction f with
  | atom a => exact ((steady_atom a).mp hf).eq h hh
  | id => rfl
  | comp f k ih jh =>
    obtain ⟨hf,hk⟩ := (steady_comp ..).mp hf
    rw [testMat_comp, testMat_comp, ih hf, jh hk]

lemma of_le (hf : f.Steady p n r g) (hle : s ≤ r) :
    f.Steady p n s g :=
  All.imp hf fun _ ha => ha.of_le hle

lemma change (hf : f.Steady p n r g) (hh : r.Labels h) :
    f.Steady p n r h :=
  All.imp hf fun _ ha => ha.change hh

lemma weaken (hf : f.Steady p n r g) (hle : m ≤ n) :
    f.Steady p m r g :=
  All.imp hf fun _ ha => ha.weaken hle

lemma left (hf : f.Steady p n r g) (w : Wrd I) :
    (f.left w).Steady p n r g := by
  rw [WOp.Steady, all_left]
  exact All.imp hf fun _ ha => ha.left w

lemma right (hf : f.Steady p n r g) (w : Wrd I) :
    (f.right w).Steady p n r g := by
  rw [WOp.Steady, all_right]
  exact All.imp hf fun _ ha => ha.right w

lemma tensor (hf : f.Steady p n r g) (hl : l.Steady p n r g) :
    (f.tensor l).Steady p n r g :=
  (hf.right u).comp (hl.left y)

lemma reaxis {σ : I → J} {g : J → GQ} (hf : f.Steady p n r (g ∘ σ)) :
    (f.reaxis σ).Steady p n (r.reaxis σ) g := by
  rw [WOp.Steady, all_reaxis]
  exact All.imp hf fun _ ha => ha.reaxis

lemma extend {σ : I → J} (hf : f.Steady p n r g) (hσ : Function.Injective σ) :
    ∃ g' : J → GQ, g' ∘ σ = g ∧ (f.reaxis σ).Steady p n (r.reaxis σ) g' := by
  let g' := Function.extend σ g (fun _ => 1)
  have he : g' ∘ σ = g := funext fun i => hσ.extend_apply g (fun _ => 1) i
  rw [← he] at hf
  exact ⟨g', he, hf.reaxis⟩

end Steady

end WOp

end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
