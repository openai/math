module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.Same
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Burst
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Remove
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.SpinRemoval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Ctrl.Tame
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Branch.Fits.Over

/-!
# Direct removals

`Epoch.unplug`: wide removal of a burst leaf.
Ready in a full family and thus gives `Good.remove`.
Compatibility with same-root restriction.

For a ripe insertion family get its whole diagram with removals in PCat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6

open _root_.CategoryTheory CategoryTheory Log _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound SharedCat P3.Stars P4 Wide Cable

namespace Cable.Station.Pace

variable {V : Type} {D : Station V} {C : Type*} [Category* C] [Preadditive C]

lemma guide {X Y : Wide V C} {a c F} (h : D.Pace a c F) {f : X ⟶ Y} (hf : f.Fits F) :
    D.Guide a c f where
  diag hd h0 := hf.allows (h.diag hd h0)
  pole hd ht m := hf.allows (h.pole hd ht m)

lemma shift {v} (hv : v ∈ D.S) {c t : ℝ} (hc : 1 ≤ c) (ht : t ≤ c) :
    D.Pace 0 c (Fee.shift (Finsupp.single v t)) := by
  have hc' := zero_le_one.trans hc
  have bound (w : V) : Finsupp.single v t w ≤ c := by
    classical
    rw [Finsupp.single_apply]
    split
    · exact ht
    exact hc'
  refine ⟨hc',fun w hw => ?_,fun w _ x _ => ?_,fun w _ x hx => ?_⟩
  · have ne : w ≠ v := by rintro rfl; exact hw hv
    simp [ne]
  · simpa using bound w
  · rw [mul_add,mul_one,add_comm c]
    exact add_le_add (le_mul_of_one_le_left hx hc) (bound w)

end Cable.Station.Pace

lemma fee_rescale_shift {V : Type} (d d' : Wide.Dilation) (eq : d' = d) (v : V) (t : ℝ) :
    (Fee.shift (Finsupp.single v t)).rescale d d' = Fee.shift (Finsupp.single v (t / d.s)) := by
  rw [eq,Fee.rescale_shift,Dilation.invFee_pay,Finsupp.smul_single,smul_eq_mul,div_eq_inv_mul]

namespace Epoch

variable {s : Finset ℝ} {e : Epoch} {I : Type} {b : Bgt I}

/-- Ready at zero delay for a shift loss at one open place. -/
lemma readyMap_shift {X Y : I → Wide (Place ℚ) (Raw e.R.A)} {f : ∀ i, X i ⟶ Y i}
    (h : e.signal.GoodMap (e.base s b) f)
    {v : Place ℚ} (hv : v ∈ e.station.S) {t : I → ℝ}
    (hf : ∀ i, (f i).Fits (Fee.shift (Finsupp.single v (t i))))
    (bound : ∃ c, 0 < c ∧ ∀ i, t i ≤ c * b.rate i) :
    e.signal.ReadyMap (e.base s b) 0 f where
  toGoodMap := h
  fee := by
    obtain ⟨c,_,p⟩ := bound
    refine ⟨_,Fee.Tame.shift (SmallPole.single (v := fun _ => v) (.const ..)
      ((Moderate.const _ c).mul b.rate_bound.moderate)),
      fun i => (hf i).mono ?_⟩
    rw [Fee.shift_le_shift]
    exact Finsupp.single_le_single.mpr (p i)
  book := by
    obtain ⟨c,_,p⟩ := bound
    refine ⟨fun i => b.rate i * max 1 c, (PBase.Bill.rate _).mul (.const ..), ?_, ?_⟩
    · exact fun i => mul_nonneg (b.rate_pos i).le (by positivity)
    intro i x y hy hxy
    have p' : t i ≤ b.rate i * max 1 c := by
      rw [mul_comm]
      exact (p i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (b.rate_pos i).le)
    exact ((Station.Pace.shift hv (one_le_mul_of_one_le_of_one_le (b.one_le_rate i)
      (le_max_left ..)) p').guide (hf i)).diag (by simpa using hxy) hy

/-- Direct removal in nominal coordinates. -/
@[instance_reducible]
def unplug (e : Epoch) (s : Finset ℝ) (k : Docking) (q : ℝ) (A B : Aster ℝ Unit) (x : ℝ) :
    (e.cable s k q B).wide ⟶ (e.cable s k q A).wide :=
  (Ribbon.remove e.toContext (e.ribbon s k q B) (e.ribbon s k q A)
    (k.branch B x)).rescale (k.dil B.root) (k.dil A.root)

namespace Burst

variable {A B : Short s} {x : ℝ} (h : e.Burst A B x) (hs : e.Zone s) (k : Docking) (q : ℝ)
include h hs

lemma unplug_fits :
    (e.unplug s k q A B x).Fits (Fee.shift (Finsupp.single Place.three (e.key k B x))) := by
  have r := ((h.applies k q).fits.remove (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)).rescale
    (k.dil B.val.root) (k.dil A.val.root)
  rw [Branch.fee,fee_rescale_shift _ _ (congrArg _ h.root), h.cost,
    mul_div_cancel_right₀ _ (k.scale_pos _).ne'] at r
  exact r

@[reassoc]
lemma unplug_retract :
    e.spin s k q q A B ≫ e.unplug s k q A B x = 𝟙 _ :=
  (Hom.rescale_comp ..).trans
    ((congrArg _ ((h.applies k q).retract (e.ribbon_valid hs ..)
      (e.ribbon_valid hs ..))).trans (Hom.rescale_id ..))

@[reassoc]
lemma unplug_square {C D : Short s} (h' : e.Burst C D x)
    (hw : B.val.wind x = D.val.wind x)
    (hAC : A ≤ C) (hBD : B ≤ D)
    (root : A.val.root = C.val.root) {r} (cut : q ≤ r) :
    e.spin s k q r B D ≫ e.unplug s k r C D x =
      e.unplug s k q A B x ≫ e.spin s k q r A C := by
  have root' := h.root.symm.trans (root.trans h'.root)
  have last := (h'.applies k r).run (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)
  rw [← k.branch_congr root' hw] at last
  have ride := Branch.Ride.mk
    ((h.applies k q).run (e.ribbon_valid hs ..) (e.ribbon_valid hs ..))
    last ⟨rfl,rfl⟩
  have sq := ride.switch ((Adm.same hBD root' cut).switch e s k)
    ((Adm.same hAC root cut).switch e s k)
  unfold unplug
  rw [← k.branch_congr root' hw]
  exact (Hom.rescale_comp ..).trans ((congrArg _ sq.symm).trans (Hom.rescale_comp ..).symm)

end Burst

variable {k : I → Docking} {q : I → ℝ} {A B : I → Short s} {x : I → ℝ}

lemma Full.unplug_gate (h : e.Full b k A B x) (hs : e.Zone s) :
    ∃ c, 0 < c ∧ ∀ i (q : ℝ), e.station.Guide 0 (c * b.rate i)
      (e.unplug s (k i) q (A i) (B i) (x i)) := by
  obtain ⟨c,hc,p⟩ := h.cost
  refine ⟨max c 1, by positivity, fun i q => ?_⟩
  exact (Station.Pace.shift e.station.q_mem
    (one_le_mul_of_one_le_of_one_le (le_max_right ..) (b.one_le_rate i))
    ((p i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (b.rate_pos i).le))).guide
      ((h.burst i).unplug_fits hs _ q)

namespace Good

variable (hA : e.Good b k q A) (hB : e.Good b k q B) (hs : e.Zone s)
    (h : e.Full b k A B x)

include hA hB hs h in
lemma physical_remove :
    e.signal.GoodMap (e.base s b) (fun i => Ribbon.remove e.toContext
      (e.ribbon s (k i) (q i) (B i)) (e.ribbon s (k i) (q i) (A i))
      ((k i).branch (B i) (x i))) := by
  have fit i := ((h.burst i).applies (k i) (q i)).fits
  exact signal_goodMap ((h.ctrl hB).remove_tame (hB.ctrl hs) (hA.ctrl hs) fit)
    (fun i => ((fit i).remove_over (e.ribbon_valid hs ..) (e.ribbon_valid hs ..)).mono
      (e.inBlock_mono (e.axes_ribbon (B i).face_subset ..)))

include hA hB hs h in
lemma unplug_ready :
    e.signal.ReadyMap (e.base s b) 0 (fun i => e.unplug s (k i) (q i) (A i) (B i) (x i)) :=
  readyMap_shift ((hA.physical_remove hB hs h).rescale hB.soft hA.soft)
    e.station.q_mem (fun i => (h.burst i).unplug_fits hs _ _) h.cost

/-- Direct removal in PCat. -/
def remove : hB.y hs ⟶ hA.y hs :=
  (hB.ready hs).mapY (hA.ready hs) (hA.unplug_ready hB hs h)

lemma reindex_remove {J : Type} {c : Bgt J} {p : J → I} (hp : b.Change c p) :
    (PCat.reindex (hp.can e s)).map (hA.remove hB hs h) =
      (hA.reindex hp).remove (hB.reindex hp) hs (h.reindex hp) := rfl

lemma remove_static : (hA.remove hB hs h).Static := rfl

lemma remove_del : Del 0 (hA.remove hB hs h) :=
  (hB.ready hs).mapY_del (hA.ready hs) (hA.unplug_ready hB hs h) le_rfl

@[reassoc]
lemma remove_retract :
    hA.mono hB hs h.le h.root le_rfl ≫ hA.remove hB hs h = 𝟙 _ := by
  unfold mono raw remove
  exact ((hA.ready hs).mapY_comp_eq (hB.ready hs) (hA.ready hs) _ _ _
    (fun i => (h.burst i).unplug_retract hs _ _)).trans (hA.ready hs).mapY_id

@[reassoc]
lemma remove_square {r} {C D : I → Short s}
    (hC : e.Good b k r C) (hD : e.Good b k r D) (h' : e.Full b k C D x)
    (hw : ∀ i, (B i).val.wind (x i) = (D i).val.wind (x i))
    (hAC : A ≤ C) (hBD : B ≤ D)
    (root : ∀ i, (A i).val.root = (C i).val.root)
    (root' : ∀ i, (B i).val.root = (D i).val.root) (cut : q ≤ r) :
    hB.mono hD hs hBD root' cut ≫ hC.remove hD hs h' =
      hA.remove hB hs h ≫ hA.mono hC hs hAC root cut := by
  unfold mono raw remove
  rw [Signal.Ready.mapY_comp, Signal.Ready.mapY_comp]
  exact (hB.ready hs).mapY_congr _ _ _ fun i =>
    (h.burst i).unplug_square hs _ _ (h'.burst i) (hw i) (hAC i) (hBD i) (root i) (cut i)

end Good

namespace Ripe

variable {J : Finset ℝ} {E : I → Insertion (short s) J}
    (h : e.Ripe b k q E) (hs : e.Zone s)

/-- The PCat cube of a ripe family (static diagram). -/
@[instance_reducible]
def cube : Subsets J ⥤ PCat (e.base s b) where
  obj t := (h.good t).y hs
  map {r t} f := (h.good r).mono (h.good t) hs (fun _ => bud_mono _ (leOfHom f))
    (fun _ => rfl) le_rfl
  map_id _ := Good.mono_id _ _
  map_comp _ _ := (Good.mono_comp ..).symm

def removals : Removals (h.cube hs) where
  r d := (h.good _).remove (h.good _) hs (h.full d)
  retract _ := Good.remove_retract ..
  naturality d d' l := Good.remove_square _ _ _ _ _ _ _
    (fun i => (bud_wind (E i) d.mem).trans (bud_wind (E i) d'.mem).symm)
    (fun _ => bud_mono _ l) (fun _ => bud_mono _ (d.tgt_le_tgt d' l))
    (fun _ => rfl) (fun _ => rfl) le_rfl

lemma reindex_cube {K : Type} {c : Bgt K} {p : K → I} (hp : b.Change c p) :
    h.cube hs ⋙ PCat.reindex (hp.can e s) = (h.reindex hp).cube hs := rfl

lemma reindex_removals {K : Type} {c : Bgt K} {p : K → I} (hp : b.Change c p) :
    (h.removals hs).map (PCat.reindex (hp.can e s)) = (h.reindex hp).removals hs := rfl

variable {r t : Subsets J} {x : ℝ}

lemma cube_map (f : r ⟶ t) :
    (h.cube hs).map f =
      (h.good r).mono (h.good t) hs (fun _ => bud_mono _ (leOfHom f)) (fun _ => rfl) le_rfl := rfl

lemma cube_static (f : r ⟶ t) : ((h.cube hs).map f).Static := rfl

lemma cube_del (f : r ⟶ t) : Del 0 ((h.cube hs).map f) := by
  rw [h.cube_map hs f]
  exact Good.mono_del ..

lemma removals_r (d : AddsFr x r t) :
    (h.removals hs).r d = (h.good r).remove (h.good t) hs (h.full d) := rfl

lemma removals_del (d : AddsFr x r t) : Del 0 ((h.removals hs).r d) :=
  (h.good r).remove_del (h.good t) hs (h.full d)

end Ripe
end Epoch

namespace Epoch

variable {s J : Finset ℝ} {I : Type} {b : Bgt I} {k : I → Docking}
    (e : Epoch) (hs : e.Zone s) (hk : b.Orb k) (q : ℝ → ℝ)
    {E : Insertion (short s) J} (h : e.Sweet E)

/-- Identification of fixed insertion maps. -/
lemma insertion_same {r t : Subsets J} (f : r ⟶ t) :
    (E.diagram (e.scheme hs hk q)).map f =
      ((h.ripe hk (q E.base.root)).cube hs).map f :=
  e.scheme_same hs hk q (E.stars.map f) rfl

/-- Removals for an insertion with leaf mass exceeding the baseline. -/
def removals : Removals (E.diagram (e.scheme hs hk q)) where
  r d := ((h.ripe hk (q E.base.root)).removals hs).r d
  retract d := by
    rw [e.insertion_same hs hk q h]
    exact Removals.retract ..
  naturality d d' l := by
    rw [e.insertion_same hs hk q h, e.insertion_same hs hk q h]
    exact Removals.naturality ..

variable {x : ℝ} {r t : Subsets J}

lemma removals_r (d : AddsFr x r t) :
    (e.removals hs hk q h).r d =
      (hk.good e (q E.base.root) (bud E r)).remove
        (hk.good e (q E.base.root) (bud E t)) hs
        ((bud_burst E d (h x d.mem_base)).full hk) := rfl

lemma removals_del (d : AddsFr x r t) :
    Del 0 ((e.removals hs hk q h).r d) :=
  (h.ripe hk (q E.base.root)).removals_del hs d

lemma removals_static (d : AddsFr x r t) :
    ((e.removals hs hk q h).r d).Static := rfl

lemma reindex_removals {K : Type} {c : Bgt K} {p : K → I} (hp : b.Change c p) :
    (e.removals hs hk q h).map (PCat.reindex (hp.can e s)) =
      e.removals hs (hk.reindex hp) q h := rfl

end Epoch
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6
