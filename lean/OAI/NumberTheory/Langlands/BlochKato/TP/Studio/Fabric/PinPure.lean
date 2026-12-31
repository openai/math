module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Cone

/-! Purity on caps. Criterion asks purity of pin slots for every sub-band. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
open Function DC

variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {F : Fabric R D} {e : ℝ →+o D} {L : Set D} {a b c d : D} {s t : ℝ}

variable (F e) in
structure CapClean (L : Set D) (d : D) : Prop where
  reg : F.RadReg e L
  bands (s t : ℝ) : 0 ≤ s → 0 ≤ t → (F.slot (insert (e t) L) (d - e s)).Pure 0

lemma CapClean.slot (h : F.CapClean e L d) (ht : 0 ≤ t) :
    (F.slot (insert (e t) L) d).Pure 0 := by
  simpa using h.bands 0 t le_rfl ht

lemma CapClean.tail (h : F.CapClean e L d) (hs : 0 ≤ s) :
    F.CapClean e L (d - e s) := by
  refine ⟨h.reg,fun u v hu hv => ?_⟩
  rw [sub_sub,← map_add]; exact h.bands _ _ (add_nonneg hs hu) hv


variable (F e) in
/-- Inserting a pin strip into a wider one, with their bottom depths aligned. -/
lemma tailTo (L d) (hs : 0 ≤ s) (i : s ≤ t) :
    F.To (insert (e (t-s)) L) (d - e s) (insert (e t) L) d := by
  have st := sub_le_self d (map_nonneg e hs)
  refine ⟨F.mono st,?_⟩
  rw [F.den_insert (map_nonneg e (sub_nonneg.mpr i)),
    F.den_insert (map_nonneg e (hs.trans i)),map_sub,sub_sub_sub_cancel_right]
  exact sup_le_sup_left (F.den_mono L st) _

lemma RadReg.interval (h : F.RadReg e L) (d) (hs : 0 ≤ s) (i : s ≤ t) :
    DC.Short (F.tailTo e L d hs i).map (F.shortenTo e L d hs i).map := by
  have ns := map_nonneg e hs
  have nt := map_nonneg e (hs.trans i)
  refine .ofSES ⟨?_,?_,?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [To.map_rf,F.rf_zero,F.rf_zero,F.den_insert nt,F.den_insert
      (map_nonneg e (sub_nonneg.mpr i)),
      show d - e s - e (t-s) = d-e t by rw [map_sub,sub_sub_sub_cancel_right],
      Sub.sup_space,Submodule.mem_sup,Sub.sup_space,Submodule.mem_sup]
    rintro ⟨y,hy,z,hz,hx⟩
    change y+z=x.val at hx
    refine ⟨y,hy,z,(F.monic_iff ns L).mp (h.monic hs) _ ⟨?_,hz⟩,hx⟩
    rw [show z=x.val-y by rw [← hx,add_sub_cancel_left]]
    exact Submodule.sub_mem _ x.prop (F.mono (sub_le_sub_left (e.monotone' i) d) hy)
  · intro x
    constructor
    · obtain ⟨x,rfl⟩ := F.cut_surj _ _ _ x
      have sh : (F.shortenTo e L d hs i).map.f ((F.cut L _ _).f x) =
          (F.cut L _ _).f x := by
        obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
        rw [cut_rf,To.map_rf,cut_rf]
      rw [sh,F.exact_cut L ns d]
      rintro ⟨y,rfl⟩
      exact ⟨(F.cut L _ _).f y,by obtain ⟨y,rfl⟩ := F.rf_surj _ _ y; rw [cut_rf,To.map_rf,up_rf,cut_rf]⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
      rw [To.map_rf,To.map_rf,F.rf_zero]
      exact F.le_den (Set.mem_insert _ _) ns d y.prop
  · intro x
    obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    exact ⟨(F.rf _ _).f x,by rw [To.map_rf]⟩

private lemma primitive_lift {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : Short f g) {i j : ℤ} (hi : i+1=j) (hv : X.Van j)
    {y : Y} (hy : Y.p j y = y) (dy : Y.d y = 0)
    {z : Z} (hz : Z.p i z = z) (dz : Z.d z = g.f y) :
    ∃ w, Y.p i w = w ∧ Y.d w = y ∧ g.f w = z := by
  obtain ⟨w,pw,gw⟩ := h.surj hz
  obtain ⟨x,px,fx⟩ := h.lift
    (show Y.p j (y-Y.d w) = _ by rw [map_sub,hy,Y.homog_d hi pw])
    (by rw [map_sub,← g.d_f,gw,dz,sub_self])
  have dx := h.cycle px (by simp [fx,dy])
  obtain ⟨u,pu,du⟩ := X.exists_primitive i hi px dx (hv.elim ..)
  exact ⟨f.f u + w,
    by rw [map_add,f.homog pu,pw],
    by rw [map_add,f.d_f,du,fx,sub_add_cancel],
    by rw [map_add,h.zero pu,zero_add,gw]⟩

lemma CapClean.pure (h : F.CapClean e L d) : (F.cap [e] L d).Pure 0 := by
  intro j jne
  rw [van_iff]
  intro y hy dy
  let E := F.capEval [e] L d
  let A (t : ℝ) := F.slot (insert (e t) L) d
  let P (t) (ht : 0 ≤ t) (x : A t) :=
    (A t).p (j - 1) x = x ∧ (A t).d x = (E t ht).f y
  obtain ⟨x,hx⟩ : ∃ x, P 0 le_rfl x :=
    (A 0).exists_primitive _ (sub_add_cancel j 1)
      ((E 0 le_rfl).homog hy) ((E 0 le_rfl).cycle dy)
      ((h.slot le_rfl j jne).elim ..)
  obtain ⟨z,-,hz⟩ := F.cap_lift [e] L d P
    (by
      rintro s t hs i w ⟨hw,dw⟩
      let g := (F.shortenTo e L d hs i).map
      refine ⟨g.homog hw,?_⟩
      exact (g.d_f w).trans ((congrArg g.f dw).trans
        (F.capEval_short [e] L d hs i y)))
    (by
      rintro s t hs i w ⟨hw,dw⟩
      have hv := h.bands s (t-s) hs (sub_nonneg.mpr i) j jne
      obtain ⟨v,hv,dv,gv⟩ := primitive_lift (h.reg.interval d hs i)
        (sub_add_cancel j 1) hv ((E t _).homog hy) ((E t _).cycle dy) hw
        (dw.trans (F.capEval_short [e] L d hs i y).symm)
      exact ⟨v,⟨hv,dv⟩,gv⟩) le_rfl x hx
  refine ⟨z,F.cap_ext _ _ _ fun t ht =>
    ((E t ht).d_f z).symm.trans (hz t ht).2⟩

private lemma cycles_surj {X Y Z : DC R} {f : X ⟶d Y} {g : Y ⟶d Z}
    (h : Short f g) (hv : X.Van 1) : Surjective (g.cycles 0) := by
  intro x
  obtain ⟨w,pw,dw,gw⟩ := primitive_lift (i:=0) (j:=1) h rfl hv
    (map_zero _) (map_zero _) x.property.1 (by rw [x.property.2,map_zero])
  exact ⟨⟨w,pw,dw⟩,Subtype.ext gw⟩

lemma CapClean.eval_cycles_surj (h : F.CapClean e L d) (ht : 0 ≤ t) :
    Surjective ((F.capEval [e] L d t ht).cycles 0) :=
  cycles_surj (.ofSES (F.capShort e h.reg d ht)) ((h.tail ht).pure 1 (by decide))


lemma CapClean.shorten_cycles_surj (h : F.CapClean e L d)
    (hs : 0 ≤ s) (i : s ≤ t) :
    Surjective ((F.shortenTo e L d hs i).map.cycles 0) :=
  cycles_surj (h.reg.interval d hs i)
    (h.bands s (t-s) hs (sub_nonneg.mpr i) 1 (by decide))

section cycles
open Local
variable {S T : List (ℝ →+o D)} {j : ℤ}

lemma cycle_ext {x y : (F.cap S L d).cycles j}
    (h : ∀ t ht, (F.capEval S L d t ht).cycles j x = (F.capEval S L d t ht).cycles j y) :
    x=y :=
  Subtype.ext (F.cap_ext _ _ _ fun t ht => congrArg Subtype.val (h t ht))

set_option backward.isDefEq.respectTransparency.types false in
lemma cycle_exists
    (x : ∀ t, 0 ≤ t → (F.slot (panes S L t) d).cycles j)
    (h : ∀ {s t} (hs : 0 ≤ s) (i : s ≤ t),
      (F.panesTo S L d hs i).map.cycles j (x t (hs.trans i)) = x s hs) :
    ∃ y, ∀ t ht, (F.capEval S L d t ht).cycles j y = x t ht := by
  refine ⟨⟨F.capMk S L d (fun t ht => (x t ht).1) (fun hs i =>
    congrArg Subtype.val (h hs i)),?_,?_⟩,fun _ _ => Subtype.ext (by simp)⟩
  · refine F.cap_ext _ _ _ fun t ht => ?_
    rw [← Hom.p_f,capEval_mk]
    exact (x t ht).property.1
  · refine F.cap_ext _ _ _ fun t ht => ?_
    rw [← Hom.d_f,capEval_mk,map_zero]
    exact (x t ht).property.2


namespace CapBy
variable {G : Fabric R D} {M : Set D}
  {f : F.cap S L a ⟶d G.cap T M b} (p : CapBy f)

lemma eval_cycle (x) (t) (ht : 0 ≤ t) :
    (G.capEval T M b t ht).cycles j (f.cycles j x) =
    (p.stage t ht).cycles j ((F.capEval S L a t ht).cycles j x) :=
  Subtype.ext (p.eval ..)

lemma nat_cycle (hs : 0 ≤ s) (i : s ≤ t) (x) :
    (G.panesTo T M b hs i).map.cycles j ((p.stage t (hs.trans i)).cycles j x) =
    (p.stage s hs).cycles j ((F.panesTo S L a hs i).map.cycles j x) :=
  Subtype.ext (p.nat hs i x)

lemma cycle_inj (h : ∀ t ht, Injective ((p.stage t ht).cycles j)) :
    Injective (f.cycles j) :=
  fun _ _ e => cycle_ext fun t ht => h t ht (by rw [← p.eval_cycle,← p.eval_cycle,e])

lemma cycle_bij (h : ∀ t ht, Bijective ((p.stage t ht).cycles j)) :
    Bijective (f.cycles j) := by
  refine ⟨p.cycle_inj (fun t ht => (h t ht).1),?_⟩
  intro y
  choose x hx using fun t ht => (h t ht).2 ((G.capEval T M b t ht).cycles j y)
  obtain ⟨z,hz⟩ := cycle_exists x (fun {s t} hs i => (h s hs).1 (by
    rw [← p.nat_cycle hs i,hx,hx]
    exact Subtype.ext (G.capEval_short T M b hs i y)))
  exact ⟨z,cycle_ext fun t ht => by rw [p.eval_cycle,hz,hx]⟩

end CapBy
end cycles

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
