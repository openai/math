module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Mirror
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Tasks
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor

/-!
# Consequences of reflection

Batch fusion for plus events; and vertical naturality, using only
the pure step.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]

open Arr

variable {p : Probe}

namespace Active
section
variable {S : Finset Draw} (hs : k.Active L S)
include hs

theorem pinArr_union (hd : Compatible D) (sep : Separate S D) (hp : p ∈ probes S)
    {t} (ht : t ∈ T.H p.gd) :
    k.pinArr (S ∪ D) p t = k.pinArr S p t * (k.testSeat D).id := by
  have ha : t ∈ T.H (pinBase S + p.gd - pinBase S) := by rwa [add_sub_cancel_left]
  have hb := k.pinBase_mem hd
  rw [pinArr, pinBase_union sep, add_right_comm, ← mul_one t,
    (k.test_union hs.compat hd sep).map hs.pin_mem (hs.pin_end_mem hp) hb hb ha
      (T.one_at _),
    (k.test_fine hd).map_one hb, mul_one]

theorem legArr_union (sep : Separate S D) (hp : p ∈ probes S)
    {s} (hx : s ∈ T.H p.fd) :
    legArr T W (S ∪ D) p s = legArr T W S p s * (litSeat T W D).id := by
  have ha : p.leg T s ∈ T.H (scan S + p.dl - scan S) := by
    rw [add_sub_cancel_left, Probe.leg, Probe.dl]
    split
    · exact T.one_mem
    · exact hx
  have hb := (W.marker_pd T _).mem (scan_dp D).toPD
  rw [legArr, legs_union, scan_union sep, add_right_comm, ← mul_one (p.leg T s),
    (W.marker_product T sep.legs).map hs.scan_mem (hs.leg_mem hp) hb hb ha (T.one_at _),
    (W.marker_pd T _).map_one hb]
  rfl

theorem outArr_union (hd : Compatible D) (sep : Separate S D) (hp : p ∈ probes S)
    {s} (hx : s ∈ T.H p.fd) {t} (ht : t ∈ T.H p.gd) (j) :
    k.outArr (S ∪ D) p s t j = k.outArr S p s t j * (k.ext D).id := by
  have wheel {X} (h : Tint X (region D)) :
      Commute X.id ((spinGear W S p).e false j) := by
    have a := Tint.apart ((hs.compat.spin_tint W).mono eyes_region) h sep
    apply commute_of_apart
    · rw [(hs.spinGear_on hp).src]; exact a.symm
    · rw [(hs.spinGear_on hp).tgt]; exact a.symm
  have leg := (lit_tint T W D).mono legs_region
  have test : Commute (litSeat T W D).id (k.pinArr S p t) := by
    apply commute_of_apart
    · rw [(hs.pin_on p t).src]
      exact (Tint.apart ((k.seat_tint hs.compat).mono pins_region) leg sep).symm
    · rw [(hs.pin_on p t).tgt]
      exact (Tint.apart ((hs.pin_tint hp).mono pins_region) leg sep).symm
  rw [outArr, outArr, hs.pinArr_union hd sep hp ht, hs.legArr_union sep hp hx,
    hs.compat.spinGear_union W hd sep ((Probe.mem _).mp hp), Gear.after_e,
    (wheel ((k.seat_tint hd).mono pins_region)).mul_mul_mul_comm,
    (test.mul_right (wheel leg)).mul_mul_mul_comm, ext, passive, Ob.id_mul, Ob.id_mul]

theorem mirror_union (hd : Compatible D) (h : k.Active L (S ∪ D))
    (sep : Separate S D) (hp : p ∈ probes S)
    {x} (hx : x ∈ T.H p.flip.d) :
    k.mirror L (S ∪ D) p x = k.mirror L S p x * (k.ext D).id := by
  have hp' : p ∈ probes (S ∪ D) :=
    p.mem.mpr (Finset.mem_union_left D (p.mem.mp hp))
  refine hs.mirror_relation h hp hp'
    (fun f f' => f' = f * (k.ext D).id) ?_ ?_ hx
  · rintro f g _ _ e _ rfl rfl
    exact (add_mul_arr e _).symm
  · intro s hx t ht j
    rw [hs.outArr_union hd sep hp hx ht, mul_assoc]

end

theorem plus_spectator (h : k.Active L D) (hp : p ∈ probes D) (U : W.G.Ob) :
    k.plus L D p * U.full =
      (W.η.arr (k.mirror L D p (p.flip.sections T).1) * U.id).ker ⊓
      (W.η.arr (k.mirror L D p (p.flip.sections T).2) * U.id).ker := by
  have bound (x) :
      (W.η.arr (k.mirror L D p x)).ker ≤ (k.ghost L D).full := by
    simpa only [(W.η.arr_on (h.mirror_on hp x)).src] using
      (W.η.arr (k.mirror L D p x)).ker_le_full
  rw [h.plus_mirror hp, ker_mul_id, ker_mul_id, Cut.inf_mul_cut (bound _) (bound _) le_rfl]

theorem plus_union {S} (hs : k.Active L S) (hd : Compatible D)
    (h : k.Active L (S ∪ D)) (sep : Separate S D) (hp : p ∈ probes S) :
    k.plus L (S ∪ D) p = k.plus L S p * (k.engine.gext D).full := by
  have hp' : p ∈ probes (S ∪ D) :=
    p.mem.mpr (Finset.mem_union_left D (p.mem.mp hp))
  rw [hs.plus_spectator hp, h.plus_mirror hp',
    hs.mirror_union hd h sep hp p.flip.pencil.left,
    hs.mirror_union hd h sep hp p.flip.pencil.right, W.η.arr_mulT, W.η.arr_idT, W.η.arr_mulT, W.η.arr_idT]
  rfl

end Active

section
variable {C : Sheet} [C.Tensor]

/-- Viewing pencil objects in another category with vertical spectator. -/
structure Window (η κ : W.C.Map C) (D : Finset Draw) : Prop where
  ob (X) {Y} : Tint Y (region D) → η.ob (X*Y) = η.ob X * κ.ob Y
  arr (f) {g : W.C.Arr} : Tint g.src (region D) → Tint g.tgt (region D) →
    η.arr (f*g) = η.arr f * κ.arr g

def shadow (η : W.C.Map C) (k : Kit T W P) (L : Arena T W P) (D : Finset Draw) (p : Probe) :=
  (η.arr (k.mirror L D p (p.flip.sections T).1)).ker ⊓
  (η.arr (k.mirror L D p (p.flip.sections T).2)).ker

theorem Active.shadow_on (h : k.Active L D) (hp : p ∈ probes D)
    {η κ : W.C.Map C} (v : Window η κ D) (x) :
    η.arr (k.mirror L D p x) :ₒ
      η.ob L.slot * κ.ob (k.ext D) ⟶ η.ob (L.lift p) * κ.ob (k.out D p) := by
  rw [← v.ob _ (k.ext_tint h.compat), ← v.ob _ (h.out_tint hp)]
  exact η.arr_on (h.mirror_on hp x)

private theorem ker_carry {X X' Y Y'} {a b f g : C.Arr}
    (ha : a :ₒ X ⟶ Y) (hb : b :ₒ X' ⟶ Y')
    (hf : f :ₒ X ⟶ X') (hg : g :ₒ Y ⟶ Y')
    (e : g ⊚ a = b ⊚ f) :
    f.map a.ker ≤ b.ker := by
  rw [map_le_iff_le_comap]

  · rw [← ker_comp (hf.tgt.trans hb.src.symm), ← e, ker_comp (ha.tgt.trans hg.src.symm)]
    exact ker_le_comap _ _
  · rw [hf.src, ← ha.src]
    exact ker_le_full _

variable {L' : Arena T W P} {η η' κ : W.C.Map C} [η.Total] [η'.Total] {f g : C.Arr}

theorem Active.shadow_carry (h : k.Active L D) (h' : k.Active L' D) (hp : p ∈ probes D)
    (v : Window η κ D) (v' : Window η' κ D)
    (hf : f :ₒ η.ob L.slot ⟶ η'.ob L'.slot)
    (hg : g :ₒ η.ob (L.lift p) ⟶ η'.ob (L'.lift p))
    (sq : ∀ s ∈ T.H p.fd, g ⊚ η.arr (L.liftArr p s) = η'.arr (L'.liftArr p s) ⊚ f) :
    (f * (κ.ob (k.ext D)).id).map (k.shadow η L D p) ≤ k.shadow η' L' D p := by
  have carry {x} (hx : x ∈ T.H p.flip.d) :
      (f * (κ.ob (k.ext D)).id).map (η.arr (k.mirror L D p x)).ker ≤
        (η'.arr (k.mirror L' D p x)).ker := by
    apply ker_carry (h.shadow_on hp v _) (h'.shadow_on hp v' _)
      (hf.mul ⟨rfl,rfl⟩) (hg.mul (show (κ.ob (k.out D p)).id :ₒ _ ⟶ _ from ⟨rfl,rfl⟩))
    refine h.mirror_relation h' hp hp (fun a b =>
      g * (κ.ob (k.out D p)).id ⊚ η.arr a = η'.arr b ⊚ f * (κ.ob (k.ext D)).id) ?_ ?_ hx
    · intro a b a' b' ha hb ea eb
      rw [η.arr_addT ha, η'.arr_addT hb, comp_add _ (η.arr_par ha), add_comp (η'.arr_par hb),
        ea, eb]
    · intro s hs t _ j
      have os := η.arr_on (h.lift_on hp s)
      have os' := η'.arr_on (h'.lift_on hp s)
      have ot := κ.arr_on (h.out_on hp s t j)
      have u : Tint (k.outArr D p s t j).src (region D) := by
        rw [(h.out_on hp s t j).src]; exact k.ext_tint h.compat
      have w : Tint (k.outArr D p s t j).tgt (region D) := by
        rw [(h.out_on hp s t j).tgt]; exact h.out_tint hp
      rw [v.arr _ u w, v'.arr _ u w, ← comp_mul_comp (os.tgt.trans hg.src.symm) ot.tgt,
        ← comp_mul_comp (hf.tgt.trans os'.src.symm) ot.src.symm, id_comp ot.tgt, comp_id ot.src,
        sq s hs]
  exact le_inf ((map_mono _ inf_le_left).trans (carry p.flip.pencil.left))
    ((map_mono _ inf_le_right).trans (carry p.flip.pencil.right))

theorem Active.shadow_marker (h : k.Active L D) (h' : k.Active L' D) (hp : p ∈ probes D)
    (v : Window η κ D) (v' : Window η' κ D)
    (hf : f :ₒ η.ob L.slot ⟶ η'.ob L'.slot)
    (hg : g :ₒ η.ob (L.raised p.t) ⟶ η'.ob (L'.raised p.t))
    (sq : ∀ s ∈ T.H p.t.rise,
      g ⊚ η.arr (L.marker p.t s) = η'.arr (L'.marker p.t s) ⊚ f) :
    (f * (κ.ob (k.ext D)).id).map (k.shadow η L D p) ≤ k.shadow η' L' D p := by
  by_cases hv : p.vert
  · refine h.shadow_carry (g := g) h' hp v v' hf (by simpa only [Arena.lift, ite_eq_left hv]) ?_
    simpa only [Arena.liftArr, ite_eq_left hv, Active.fd_vert hv] using sq
  · refine h.shadow_carry (g := f) h' hp v v' hf (by simpa only [Arena.lift, ite_eq_right hv]) ?_
    intro s _
    rw [Arena.liftArr, Arena.liftArr, ite_eq_right hv, ite_eq_right hv, η.arr_idT, η'.arr_idT,
      comp_id hf.src, id_comp hf.tgt]

end

/-- Acceptable generic spectator. -/
def Backdrop (U : W.G.Ob) (D : Finset Draw) : Prop :=
  ∀ ⦃Y : W.C.Ob⦄, Tint Y (region D) → (W.η.ob Y).Apart U

variable {U U' : W.G.Ob}

/-- Generic with spectator. -/
abbrev scene (U : W.G.Ob) := U.tensorRight.comp W.η

theorem Backdrop.one : Backdrop (W := W) 1 D :=
  fun _ _ => Ob.apart_one _

theorem backdrop_singleton {t : Draw}
    (h : U = 1 ∨ ∃ r, U = k.engine.gx r ∧ Disjoint t.supp r.supp) :
    Backdrop U {t} := by
  rcases h with rfl | ⟨r, rfl, hd⟩
  · exact .one
  intro Y h
  exact W.η.apart_obT (Tint.apart h (k.ext_tint .singleton) (by simpa))

theorem Backdrop.scene_window (b : Backdrop U D) : Window (scene U) W.η D where
  ob X Y h := by
    change W.η.ob (X*Y) * U = W.η.ob X * U * _
    rw [W.η.ob_mulT, mul_assoc, (b h).eq, ← mul_assoc]
  arr f g hs ht := by
    have c : Commute (W.η.arr g) U.id := by
      apply commute_of_apart
      · rw [W.η.src_arr]; exact b hs
      · rw [W.η.tgt_arr]; exact b ht
    change W.η.arr (f*g) * U.id = W.η.arr f * U.id * _
    rw [W.η.arr_mulT, mul_assoc, c.eq, ← mul_assoc]

namespace Active

variable {L' : Arena T W P}

theorem scene_arr (a) : (scene U).arr a = W.η.arr a * U.id := rfl
theorem scene_ob (A) : (scene U).ob A = W.η.ob A * U := rfl

theorem plus_scene (h : k.Active L D) (hp : p ∈ probes D) :
    k.plus L D p * U.full = k.shadow (scene U) L D p := by
  rw [shadow, scene_arr, scene_arr]
  exact h.plus_spectator hp U

theorem plus_carry (h : k.Active L D) (h' : k.Active L' D)
    (hp : p ∈ probes D) (b : Backdrop U D) (b' : Backdrop U' D)
    {f g : W.G.Arr}
    (hf : f :ₒ L.gslot * U ⟶ L'.gslot * U')
    (hg : g :ₒ W.η.ob (L.raised p.t) * U ⟶ W.η.ob (L'.raised p.t) * U')
    (sq : ∀ s ∈ T.H p.t.rise,
      g ⊚ W.η.arr (L.marker p.t s) * U.id = W.η.arr (L'.marker p.t s) * U'.id ⊚ f) :
    (f * (W.η.ob (k.ext D)).id).map (k.plus L D p * U.full) ≤
      k.plus L' D p * U'.full := by
  rw [h.plus_scene hp, h'.plus_scene hp]
  apply h.shadow_marker (f := f) (g := g) h' hp b.scene_window b'.scene_window
  · simpa only [scene_ob] using hf
  · simpa only [scene_ob] using hg
  · simpa only [scene_arr] using sq

theorem window_red (v : W.Place) (d : ℝ) : Window (ν v d) W.C.idMap D where
  ob _ _ _ := (mul_assoc _ _ _).symm
  arr _ _ _ _ := (mul_assoc _ _ _).symm

theorem plusAt_shadow (h : k.Active L D) (hp : p ∈ probes D) (q : Nat.Primes) (d : ℝ) :
    k.plusAt L D q d p = k.shadow (ν (W.place q) d) L D p :=
  h.mirror_kernel hp (ν (W.place q) d) (h.red_ex _ _)

theorem plusAt_carry (h : k.Active L D) (h' : k.Active L' D)
    (hp : p ∈ probes D) {q : Nat.Primes} {d : ℝ}
    {f g : W.C.Arr}
    (hf : f :ₒ (W.place q).red d L.slot ⟶ (W.place q).red d L'.slot)
    (hg : g :ₒ (W.place q).red d (L.raised p.t) ⟶ (W.place q).red d (L'.raised p.t))
    (sq : ∀ s ∈ T.H p.t.rise,
      g ⊚ (W.place q).redArr d (L.marker p.t s) =
      (W.place q).redArr d (L'.marker p.t s) ⊚ f) :
    (f * (k.ext D).id).map (k.plusAt L D q d p) ≤ k.plusAt L' D q d p := by
  rw [h.plusAt_shadow hp, h'.plusAt_shadow hp]
  have ob (X) : (ν (W.place q) d).ob X = (W.place q).red d X := rfl
  have arr (x) : (ν (W.place q) d).arr x = (W.place q).redArr d x := rfl
  have e (X) : W.C.idMap.ob X = X := rfl
  rw [← e (k.ext D)]
  apply h.shadow_marker (f := f) (g := g) h' hp
    (window_red (W.place q) d) (window_red (W.place q) d)
  · simpa only [ob] using hf
  · simpa only [ob] using hg
  · simpa only [arr] using sq

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
