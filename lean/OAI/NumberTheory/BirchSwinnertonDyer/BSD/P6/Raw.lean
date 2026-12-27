module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Pace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Static restriction and switching

Wide arrows for static switches: `Epoch.spin` (rescaled spin map).
For a good family at some budget, any admissible family of restrictions
gives a Ready map, with more detailed control `spin_gate`;
thus a map `Good.raw` in PCat.

For fixed-root maps see `Good.mono`.

These contain no time corrections; so the delay condition lets us
bound decay depth via the static time charge, but isn't realized by
the time support of `raw` (it has time 0). We'll recover actual delay
in the analytic switching construction later.

All commute definitionally with reindexing by a budget change.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory Limits Log P3.Stars P4 Wide Cable Real

namespace Epoch

variable {I : Type} {s : Finset ℝ}

/-- Nominal switching conditions. -/
structure Adm (a q r : ℝ) (A B : Aster ℝ Unit) : Prop where
  le : A ≤ B
  can : A.CanSwitch B q r
  delay : A.Delay a B

namespace Adm

variable {a q r : ℝ} {A B : Aster ℝ Unit}

lemma same (le : A ≤ B) (root : A.root = B.root) (cut : q ≤ r) : Adm 0 q r A B where
  le := le
  can := Aster.canSwitch_same root cut
  delay x _ := by simp [root]

lemma refl (q : ℝ) (A : Aster ℝ Unit) : Adm 0 q q A A :=
  same le_rfl rfl le_rfl

lemma inclines (h : Adm a q r A B) (hne : B.mask.Nonempty) : Inclines a A B :=
  .of_delay h.le h.delay hne

lemma switch (h : Adm a q r A B) (e : Epoch) (s) (k) :
    (e.ribbon s k q A).Switch (e.ribbon s k r B) :=
  Ribbon.Switch.primary (X := e.ribbon s k q A) (Y := e.ribbon s k r B)
    (by simpa using h.le) le_rfl
    ((Aster.canSwitch_uniform ..).mpr (k.physical_switch h.can)) e.V

end Adm

variable (e : Epoch)

/-- Rescaled physical spin map. -/
@[instance_reducible]
def spin (s : Finset ℝ) (k : Docking) (q r : ℝ) (A B : Aster ℝ Unit) :
    (e.cable s k q A).wide ⟶ (e.cable s k r B).wide :=
  (Ribbon.res e.toContext (e.ribbon s k q A) (e.ribbon s k r B)).rescale
    (k.dil A.root) (k.dil B.root)

section

variable (hs : e.Zone s) (k : Docking)
include hs

lemma spin_id (q : ℝ) (A : Short s) :
    e.spin s k q q A A = 𝟙 _ := by
  rw [spin,Ribbon.res_self (e.ribbon_valid hs ..)]
  exact Hom.rescale_id ..

lemma physical_dead (q : ℝ) (A : Short s) (hA : A.val.mask = ∅) :
    IsZero (e.physicalCable s k q A).wide :=
  Ribbon.isZero_of_dead (e.ribbon_valid hs k q A) (by
    rw [star_ribbon,Aster.mask_uniform_nonempty]
    exact Set.not_nonempty_iff_eq_empty.mpr ((k.physical_mask_empty A).mpr hA))

lemma cable_dead (q : ℝ) (A : Short s) (hA : A.val.mask = ∅) :
    IsZero (e.cable s k q A).wide := by
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 ((e.physicalCable s k q A).wide.rescale (k.dil A.val.root)) = _
  rw [← Hom.rescale_id,(e.physical_dead hs k q A hA).eq_of_tgt (𝟙 _) 0]
  exact Hom.rescale_zero ..

variable {a q r : ℝ} {A B : Short s} (h : Adm a q r A B)
include h

lemma ribbon_link :
    Ribbon.Link e.toContext (e.ribbon s k q A) (e.ribbon s k r B) :=
  (h.switch e s k).link (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)

lemma spin_fits :
    (e.spin s k q r A B).Fits (e.fee k A B) :=
  ((h.switch e s k).fits (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)).rescale _ _

lemma spin_allows {x y}
    (hp : B.val.mask.Nonempty → (e.fee k A B).pay x ≤ y) :
    (e.spin s k q r A B).Allows x y := by
  by_cases m : B.val.mask.Nonempty
  · exact (e.spin_fits hs k h).allows (hp m)
  rw [(e.cable_dead hs k r B (Set.not_nonempty_iff_eq_empty.mp m)).eq_of_tgt (e.spin ..) 0]
  exact Hom.Allows.zero _ _ x y

@[reassoc] lemma spin_comp {b t} {C : Short s} (h' : Adm b r t B C) :
    e.spin s k q r A B ≫ e.spin s k r t B C = e.spin s k q t A C :=
  (Hom.rescale_comp ..).trans (congrArg _ ((e.ribbon_link hs k h).comp (e.ribbon_link hs k h')))

end

end Epoch

namespace Cable.Station

variable {V : Type} {C : Type*} [Category* C] [Preadditive C] {X Y : Wide V C}

/-- Depth gate for pinned readings. -/
structure Guide (D : Station V) (a c : ℝ) (f : X ⟶ Y) : Prop where
  diag {d d' : ℝ} : exp (-a) * (d' + c) ≤ d → 0 ≤ d' →
    f.Allows (D.diag (-d)) (D.diag (-d'))
  pole {d d' t t' : ℕ} : exp (-a) * (d' + c) ≤ d → c * (1+t) ≤ t' →
    ∀ m, f.Allows (D.pole d t m) (D.pole d' t' m)

lemma Guide.low {D : Station V} {a c} {f : X ⟶ Y} (h : D.Guide a c f)
    {d d' : ℕ} (hd : exp (-a) * (d' + c) ≤ d) :
    f.Allows (D.low d) (D.low d') :=
  h.diag hd (by positivity)

end Cable.Station

namespace Epoch.Good

variable {e : Epoch} {s : Finset ℝ} {I : Type} {b : Bgt I} {k : I → Docking}
    {q r : I → ℝ} {A B : I → Short s}
    (hA : e.Good b k q A) (hB : e.Good b k r B)
    (hs : e.Zone s) {a : ℝ} (h : ∀ i, Adm a (q i) (r i) (A i) (B i))

include hA hB in
lemma fee_tame (le : A ≤ B) :
    Fee.Tame Place.sizeR b.u (fun i => e.fee (k i) (A i) (B i)) :=
  (hB.geo.primaryFee_tame (X := fun i => e.ribbon s (k i) (q i) (A i))
    (fun i => (Aster.uniform_le ..).mpr (((k i).physical_le ..).mpr (le i))) e.V).rescale
    hA.soft hB.soft

include hB hs h in
lemma spin_gate :
    ∃ c, 0 < c ∧ ∀ i, e.station.Guide a (c * b.rate i)
      (e.spin s (k i) (q i) (r i) (A i) (B i)) := by
  obtain ⟨c,hc,p⟩ := hB.pace
  refine ⟨c,hc, fun i => ?_⟩
  have g m := p i _ (h i).le a ((h i).inclines m)
  exact ⟨fun hd h0 => e.spin_allows hs _ (h i) fun m => (g m).diag hd h0,
    fun hd ht K => e.spin_allows hs _ (h i) fun m => (g m).pole hd ht K⟩

include hA hB hs h in
lemma physical_goodMap :
    e.signal.GoodMap (e.base s b)
      (fun i => Ribbon.res e.toContext
        (e.ribbon s (k i) (q i) (A i)) (e.ribbon s (k i) (r i) (B i))) := by
  refine signal_goodMap ((hA.ctrl hs).switch_tame (hB.ctrl hs) (fun i => (h i).switch ..)) ?_
  intro i
  exact (((h i).switch e s _).over (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)).mono
    (e.inBlock_mono (Set.union_subset (e.axes_ribbon (A i).face_subset ..)
      (e.axes_ribbon (B i).face_subset ..)))

include hA hB hs h in
lemma spin_ready :
    e.signal.ReadyMap (e.base s b) a
      (fun i => e.spin s (k i) (q i) (r i) (A i) (B i)) where
  toGoodMap := (hA.physical_goodMap hB hs h).rescale hA.soft hB.soft
  fee := ⟨_,hA.fee_tame hB (fun i => (h i).le),fun i => e.spin_fits hs _ (h i)⟩
  book := by
    obtain ⟨c,hc,p⟩ := hB.spin_gate hs h
    refine ⟨fun i => b.rate i * (exp (-a) * c),
      (PBase.Bill.rate _).mul (.const ..),
      fun i => mul_nonneg (b.rate_pos i).le (by positivity),
      fun i x y hy hd => (p i).diag ?_ hy⟩
    exact le_trans (le_of_eq (by ring)) hd

/-- Static arrow for a switch (can change root). -/
def raw : hA.y hs ⟶ hB.y hs :=
  (hA.ready hs).mapY (hB.ready hs) (hA.spin_ready hB hs h)

lemma raw_static : (hA.raw hB hs h).Static := rfl

lemma raw_decay :
    (hA.raw hB hs h).mat.Decay (e.base s b) 0 (PMatrix.drop a) :=
  (hA.ready hs).mapY_decay (hB.ready hs) (hA.spin_ready hB hs h)

lemma raw_respects {d d'} (hd : (hA.ready hs).head ≤ d) (hd' : (hB.ready hs).head ≤ d')
    (ha : ∀ i, (e.spin s (k i) (q i) (r i) (A i) (B i)).Allows
      (e.station.low (d i)) (e.station.low (d' i))) :
    (hA.raw hB hs h).floor.Respects d d' :=
  (hA.ready hs).mapY_respects _ _ hd hd' ha

lemma raw_forward (root : ∀ i, (A i).val.root = (B i).val.root) :
    Forward (hA.raw hB hs h) :=
  (hA.ready hs).mapY_forward _ _ fun i => (e.fee_same (k i) (root i)) ▸ e.spin_fits hs _ (h i)

lemma reindex_raw {J : Type} {c : Bgt J} {p : J → I} (hp : b.Change c p) :
    (PCat.reindex (hp.can e s)).map (hA.raw hB hs h) =
      (hA.reindex hp).raw (hB.reindex hp) hs (fun j => h (p j)) := rfl

lemma raw_eq {a' : ℝ} (h' : ∀ i, Adm a' (q i) (r i) (A i) (B i)) :
    hA.raw hB hs h = hA.raw hB hs h' := rfl

lemma raw_id (h' : ∀ i, Adm a (q i) (q i) (A i) (A i)) :
    hA.raw hA hs h' = 𝟙 _ :=
  ((hA.ready hs).mapY_congr (hA.ready hs) _ _ (fun i => e.spin_id hs _ _ (A i))).trans
    (hA.ready hs).mapY_id

variable {t : I → ℝ} {C : I → Short s}

@[reassoc]
lemma raw_comp (hC : e.Good b k t C)
    {a' a''} (h' : ∀ i, Adm a' (r i) (t i) (B i) (C i))
    (h'' : ∀ i, Adm a'' (q i) (t i) (A i) (C i)) :
    hA.raw hB hs h ≫ hB.raw hC hs h' = hA.raw hC hs h'' :=
  (hA.ready hs).mapY_comp_eq (hB.ready hs) _ _ _ _ fun i => e.spin_comp hs _ (h i) (h' i)

@[reassoc]
lemma raw_square (hC : e.Good b k t C)
    {r' : I → ℝ} {B' : I → Short s} (hB' : e.Good b k r' B')
    {d} (g : ∀ i, Adm d (r i) (t i) (B i) (C i))
    {a'} (h' : ∀ i, Adm a' (q i) (r' i) (A i) (B' i))
    {d'} (g' : ∀ i, Adm d' (r' i) (t i) (B' i) (C i)) :
    hA.raw hB hs h ≫ hB.raw hC hs g = hA.raw hB' hs h' ≫ hB'.raw hC hs g' := by
  refine ((hA.ready hs).mapY_comp (hB.ready hs) (hC.ready hs) _ _).trans (Eq.trans ?_
    ((hA.ready hs).mapY_comp (hB'.ready hs) (hC.ready hs) _ _).symm)
  exact (hA.ready hs).mapY_congr _ _ _ fun i =>
    (e.spin_comp hs _ (h i) (g i)).trans (e.spin_comp hs _ (h' i) (g' i)).symm

lemma dead (h : ∀ i, (A i).val.mask = ∅) : IsZero (hA.y hs) := by
  rw [IsZero.iff_id_eq_zero]
  refine (hA.ready hs).mapY_id.symm.trans (Eq.trans ?_ ((hA.ready hs).mapY_zero (hA.ready hs)))
  exact (hA.ready hs).mapY_congr _ _ _ fun i => (e.cable_dead hs _ _ _ (h i)).eq_of_tgt ..

variable (le : A ≤ B) (root : ∀ i, (A i).val.root = (B i).val.root) (cut : q ≤ r)

/-- Same root and rising cutoffs. -/
def mono : hA.y hs ⟶ hB.y hs :=
  hA.raw hB hs fun i => .same (le i) (root i) (cut i)

lemma mono_static : (hA.mono hB hs le root cut).Static := rfl

lemma mono_forward : Forward (hA.mono hB hs le root cut) :=
  hA.raw_forward hB hs _ root

lemma mono_del : SharedCat.Del 0 (hA.mono hB hs le root cut) :=
  (hA.ready hs).mapY_del (hB.ready hs)
    (hA.spin_ready hB hs fun i => .same (le i) (root i) (cut i)) le_rfl

lemma raw_eq_mono :
    hA.raw hB hs h = hA.mono hB hs le root cut := rfl

lemma reindex_mono {J : Type} {c : Bgt J} {p : J → I} (hp : b.Change c p) :
    (PCat.reindex (hp.can e s)).map (hA.mono hB hs le root cut) =
    (hA.reindex hp).mono (hB.reindex hp) hs (fun _ => le _) (fun _ => root _) (fun _ => cut _) := rfl

@[simp] lemma mono_id : hA.mono hA hs le_rfl (fun _ => rfl) le_rfl = 𝟙 _ :=
  hA.raw_id hs _

@[reassoc]
lemma mono_comp (hC : e.Good b k t C)
    (le' : B ≤ C) (root' : ∀ i, (B i).val.root = (C i).val.root) (cut' : r ≤ t) :
    hA.mono hB hs le root cut ≫ hB.mono hC hs le' root' cut' =
      hA.mono hC hs (le.trans le') (fun i => (root i).trans (root' i)) (cut.trans cut') :=
  hA.raw_comp hB hs _ hC _ _

end Epoch.Good
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
