module
public import OAI.NumberTheory.Langlands.BlochKato.Price.Bay.Track

/-!
# Coherence induction on subdivisions
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.Price.Bay

open scoped Ac

variable {O : Type} [CommRing O] {A : Site O}
variable {D : Deck A} {M : Dock D}

lemma farther_val (f : Away M) : (farther f).val = far f := rfl
lemma middle_val (o : Opt D) : (middle M o).val = plug (M:=M) o := rfl

namespace Track
variable {t i j k : ℝ} {T : Track D} (h : T.last < t)

lemma step_batch (w v : ℝ → Opt D) (o : Opt D)
    (hv : ∀ i ∈ T.s, w i = v i) (ho : w T.last = o) :
    (T.step h).batch w = farther (T.batch v) * middle T.toDock o := by
  unfold batch
  refine (Finset.noncommProd_insert_of_notMem' T.s T.last
    (fun i => (T.step h).mid i (w i)) _ T.last_not).trans ?_
  erw [Finset.map_noncommProd,T.step_mid_last,ho]
  congr 1
  apply Finset.noncommProd_congr rfl
  intro i hi
  rw [hv i hi,T.step_mid h (T.inside hi).2.ne]

lemma step_start (a) : (T.step h).start a = farther (T.start a) := rfl

lemma farther_fix {p q r : D.C} {x : Out M (p ⊗ₒ r)} (y : In (q ⊗ₒ r))
    {f : Away M} (hf : f.val x.val = x.val) :
    (farther f).val (box x y) = box x y := by
  rw [farther_val,far_box,show near f x = x from Subtype.ext hf]

lemma atom_final {c} (hc : A.Obj c) (z : Break M) (hz : finish c z = z) :
    ∃ (p q r : D.C) (x : Out M (p ⊗ₒ r)) (y : In (q ⊗ₒ r)),
      box x y = z ∧ c * y.val = y.val := by
  obtain ⟨_,_,_,x,y,rfl⟩ := has_shape z
  rw [finish_box] at hz
  exact ⟨_,_,_,_,_,hz,by rw [after_val,← mul_assoc,A.idem hc]⟩

lemma step_coherence (L : T.PathLaws)
    {I : Type} (g : Turn I) (z : I → (T.step h).V) (c : I → A.R)
    (hc : ∀ i, A.Obj (c i)) (e : ∀ i, finish (M:=T.toDock) (c i) (z i) = z i) :
    ∃ s : (T.step h).Seats z,
      ((T.step h).sweep g s).val
          (finish (g.go A c) (g.src.play (T.step h).toDock z)) =
        g.tgt.play (T.step h).toDock z := by
  choose p q r x y rep hy using fun i => atom_final (hc i) (z i) (e i)
  have eq := funext rep
  subst z
  obtain ⟨s,hs⟩ := L.coherence g (fun i => (x i).val) _
    (fun i => D.obj (p i ⊗ₒ r i)) (fun i => fixed (x i))
  let s' : (T.step h).Seats (fun i => box (x i) (y i)) := {
    a := s.a
    b := fun i => if i = T.last then fun j => peb (p j) else s.b i
    c := fun i => if i = T.last then fun j => peb (q j) else s.c i
    left j := ⟨(s.left j).1,farther_fix _ (s.left j).2⟩
    middle := by
      intro i hi j
      rcases (T.split_mid h).mp hi with rfl | ha
      · rw [ite_eq_left rfl,ite_eq_left rfl,T.step_mid_last,middle_val]
        exact ⟨D.obj _,D.obj _,plug_fix ⟨_,_,_,rfl⟩⟩
      · have ne := (T.inside ha).2.ne
        rw [ite_eq_right ne,ite_eq_right ne,T.step_mid h ne]
        obtain ⟨a,b,g⟩ := s.middle ha j
        exact ⟨a,b,farther_fix _ g⟩
  }
  refine ⟨s',?_⟩
  let o := twin D (g.go A (fun j => peb (p j))) (g.undo A (fun j => peb (q j)))
  have sw : (T.step h).sweep g s' = farther (T.sweep g s) * middle T.toDock o := by
    rw [sweep,sweep,map_mul,mul_assoc,step_start]
    refine congrArg _ (step_batch h _ _ o ?_ ?_)
    · intro i hi
      simp [s',(T.inside hi).2.ne]
    · simp [s',o]
  rw [sw]
  change far (T.sweep g s) (plug o (finish _ _)) = _
  rw [← finish_plug]
  exact g.transport x y (T.sweep g s) c hs hy

lemma farther_u (f : Away M) (hf : f.val M.u = M.u) :
    (farther f).val (extend M).u = (extend M).u := by
  change far f (plain M M.u A.e) = _
  rw [far_plain,hf]; rfl

theorem PathLaws.step (L : T.PathLaws) : (T.step h).PathLaws where
  coherence := step_coherence h L
  start_mul _ _ := by rw [step_start,L.start_mul,map_mul,step_start,step_start]
  start_u := farther_u _ L.start_u
  start_t a b := far_weave _ _ _ (L.start_t a b)
  mid_mul {i} hi w z := by
    rcases (T.split_mid h).mp hi with rfl|hi
    · rw [T.step_mid_last,T.step_mid_last,T.step_mid_last]
      exact Subtype.ext (LinearMap.ext (plug_plug w z))
    · have e := (T.inside hi).2.ne
      rw [T.step_mid h e,L.mid_mul hi,map_mul,T.step_mid h e,T.step_mid h e]
  mid_u {i} hi := by
    rcases (T.split_mid h).mp hi with rfl|hi
    · rw [T.step_mid_last,middle_val]
      change plug _ (plain _ T.u A.e) = _
      rw [plug_twin_plain,T.eu,A.idem A.obj_e]; rfl
    · rw [T.step_mid h (T.inside hi).2.ne]
      exact farther_u _ (L.mid_u hi)
  mid_t {i} hi w z x y := by
    rcases (T.split_mid h).mp hi with rfl|hi
    · rw [T.step_mid_last,T.step_mid_last,T.step_mid_last]
      exact plug_weave w z x y
    · have e := (T.inside hi).2.ne
      rw [T.step_mid h e,T.step_mid h e,T.step_mid h e]
      exact far_weave _ _ _ (L.mid_t hi w z) x y

variable (L : T.Coherent)

lemma touch_get {j} (ne : j ≠ t) (a) (x : T.V) :
    (T.step h).get j a (plain T.toDock x A.e) =
      plain T.toDock (T.get j a x) A.e := by
  by_cases e : j = T.last
  · rw [e,T.step_get_last,T.get_last,plug_twin_plain,A.idem A.obj_e]
  · rw [get,ite_eq_right (show j ≠ (T.step h).last from ne),get,ite_eq_right e,T.step_mid h e,farther_val,far_plain]

lemma step_t (x y) : (T.step h).t x y = weave (M:=T.toDock) x y := rfl
lemma step_act (a) : (T.step h).act a = finish (M:=T.toDock) a := rfl

lemma split_past (hk : k = 0 ∨ k ∈ (T.step h).s) :
    k = T.last ∨ (k = 0 ∨ k ∈ T.s) := by
  rw [split_mid] at hk
  exact or_left_comm.mp hk

lemma put_u (L : T.PathLaws) (hk : k = 0 ∨ k ∈ T.s) :
    (T.put k A.e).val T.u = T.u := by
  rcases hk with rfl|hk
  · rw [put,ite_eq_left rfl,L.start_u]
  · rw [put,ite_eq_right (T.inside hk).1.ne',L.mid_u hk]

include L
lemma sells_old (ne : j ≠ t) (e : T.Edge i j) : (T.step h).Sells i j where
  unit := by rw [T.step_old h ne,(L.sells e).unit]; rfl
  t a b := by
    rw [T.step_old h ne,(L.sells e).t,T.step_old h ne,T.step_old h ne,step_t,weave_plain,A.te]
  put a b := by
    rw [T.step_old h ne,T.step_old h ne,T.step_put h (T.left_short e.from_).ne,
        farther_val,far_plain,(L.sells e).put]
  get a b := by
    rw [T.step_old h ne,T.step_old h ne,touch_get h ne,(L.sells e).get]
  silent _ a := by rw [T.step_old h ne,step_act,finish_plain,A.idem A.obj_e]
  quiet k ni nj hk a := by
    rw [T.step_old h ne]
    rcases split_past h hk with rfl|hk
    · rw [T.step_put_last,middle_val,plug_twin_plain,A.idem A.obj_e,
        (L.sells e).silent (Ne.symm nj)]
    · rw [T.step_put h (T.left_short hk).ne,farther_val,far_plain,
        (L.sells e).quiet _ ni nj hk]

lemma sells_through (e : T.Edge i T.last) : (T.step h).Sells i t where
  unit := by rw [T.step_through h e.lt.ne,(L.sells e).unit,← plain_send T.eu];rfl
  t a b := by
    rw [T.step_through h e.lt.ne,(L.sells e).t,T.step_through h e.lt.ne,
      T.step_through h e.lt.ne,step_t,weave_send]
  put a b := by
    rw [T.step_through h e.lt.ne,T.step_through h e.lt.ne,T.step_put h e.lt.ne,
        farther_val,far_send,(L.sells e).put]
  get a b := by
    rw [T.step_through h e.lt.ne,T.step_through h e.lt.ne,T.step_get_final,
        finish_send,← get_last,(L.sells e).get]
  silent u := (u rfl).elim
  quiet k ni _ hk a := by
    rw [T.step_through h e.lt.ne]
    rcases split_past h hk with rfl|hk
    · rw [T.step_put_last,middle_val]
      exact channel_send _
    · rw [T.step_put h (T.left_short hk).ne,farther_val,far_send,
        (L.sells e).quiet _ ni (T.left_short hk).ne hk]

lemma Coherent.t_unit : T.t T.u T.u = T.u := by
  rw [← (L.sells T.end_edge).unit,← (L.sells T.end_edge).t,A.te]

lemma sells_end : (T.step h).Sells T.last t where
  unit := T.step_end h _
  t a b := by
    rw [T.step_end,T.step_end,T.step_end,step_t,weave_plain,L.t_unit]
  put a b := by
    rw [T.step_end,T.step_end,T.step_put_last,middle_val,plug_twin_plain,T.eu]
  get a b := by
    rw [T.step_end,T.step_end,T.step_get_final,finish_plain]
  silent u := (u rfl).elim
  quiet k ni _ hk a := by
    rw [T.step_end,T.step_put h ni,farther_val,far_plain,
        put_u L.toPathLaws ((split_past h hk).resolve_left ni)]

/-- Restore the spectator unitors for an interval ending at the break. -/
lemma restore (e : T.Edge i T.last) {p : A.R} (hp : A.Obj p) :
    (T.put i (A.Rinv p)).val
        (T.act (A.Rho p) (T.t (T.ticket i T.last p) T.u)) =
      T.ticket i T.last p := by
  rw [← (L.sells e).unit, ← (L.sells e).t, ← T.get_last,(L.sells e).get,
    (L.sells e).put,A.right.fr,A.idem hp,A.right.fg,A.idem hp]
  rfl

theorem Coherent.step : (T.step h).Coherent where
  toPathLaws := L.toPathLaws.step h
  sells e := by
    rcases T.step_edge h e with ⟨ne,ei⟩|⟨rfl,ei|rfl⟩
    · exact sells_old h L ne ei
    · exact sells_through h L ei
    · exact sells_end h L
  test_act a z := by
    change T.test (erase (finish a z)) = _
    rw [erase_finish,L.test_act]
    rfl
  test_ticket a := by
    change T.test (erase ((T.step h).ticket 0 t a)) = a
    rw [T.step_through h T.pos.ne,erase_send,L.test_ticket]
  cap {i j k} e hj f p hp := by
    have jt : j ≠ t := ((T.step h).inside hj).2.ne
    obtain ⟨_,e0⟩ := (T.step_edge h e).resolve_right (fun h => jt h.1)
    have ni := (T.left_short e0.from_).ne
    rw [T.step_put h ni,farther_val,T.step_old h jt,step_t]
    rcases T.step_edge h f with ⟨nk,f0⟩ | ⟨rfl,f0|rfl⟩
    · have nj := (T.left_short f0.from_).ne
      have hj0 := ((T.split_mid h).mp hj).resolve_left nj
      rw [T.step_old h nk,T.step_old h nk,weave_plain,A.te,
          T.step_shut h nj,farther_val,far_plain,touch_get h nk,far_plain,
          L.cap e0 hj0 f0 p hp]
    · have hj0 := ((T.split_mid h).mp hj).resolve_left f0.lt.ne
      rw [T.step_through h f0.lt.ne,T.step_through h ni,
        plain_send ((L.sells e0).silent f0.lt.ne p),weave_send,
        T.step_shut h f0.lt.ne, farther_val,far_send,
        T.step_get_final,finish_send,far_send,← T.get_last,L.cap e0 hj0 f0 p hp]
    · rw [T.step_end,T.step_through h ni,T.step_shut_last,middle_val,
        T.step_get_final,plug_close hp,far_send,restore L e0 hp]
