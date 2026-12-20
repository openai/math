module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.OverconvergentLifts.Collar

/-!
# Exact local resolution

The collar groups have an associated graded that, via d in
arbitrary lifts, behaves like the module with an extra digit of
precision in the inl part. This gives exactness of

disk -> B -> strip

on graded, hence in fact. For clarity, we split the two sides of
the graded proof: row surjectivity; and the kernel calculation,
where a vanishing d row at precision n+1 forces vanishing in
the graded of B at precision n.
-/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture

open Depth La Crystal OAI.NumberTheory.Transcendence ModPower

variable {p : ℕ} [Fact p.Prime] (P : Picture p)

def Steady (n j : ℕ) : Prop := ∀ k, j ≤ k → P.Good n k

variable {P} {n j : ℕ}

lemma Steady.now (h : P.Steady n j) : P.Good n j := h _ le_rfl

lemma Steady.disk (h : P.Steady n j) : Complete P.disk j :=
  Family.disk_complete P.gap h.now.far

lemma Steady.complete (h : P.Steady n j) : Complete (P.B n) j := by
  refine Complete.extension (fun _ le => (h _ le).dec (Nat.le_succ _))
    (band_complete ..) h.disk (P.ins n) (P.pt n) (P.c.insBar_injective ..) ?_ ?_
  · intro k le y
    exact ⟨fun ⟨hy,e⟩ => (h k le).kernel hy e, fun hy =>
      ⟨(h k le).net_le hy,P.pt_net hy⟩⟩
  · intro k le; ext y
    exact ⟨fun ⟨_,hx,e⟩ => e ▸ (h k le).pt_mem hx, (h k le).pt_surj⟩

lemma Good.row_surj (g : P.Good n j) (z : P.m.Idx → Wn p n) :
    ∃ y ∈ P.B n j, row j (P.d n y) = z := by
  obtain ⟨x,s⟩ := Family.signal_surj P.gap g.far (P.key g.pos z)
  obtain ⟨y,hy,rfl⟩ := g.pt_surj s.mem
  have h := s.unique P.gap g.far (g.reads hy).signal
  obtain ⟨u,hu⟩ := (P.key_zero ..).mp ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
  obtain ⟨e,he,rfl⟩ := Tail.row_surj j u
  refine ⟨P.ins n e + y, add_mem (g.ins_mem he) hy, ?_⟩
  rw [map_add,map_add]
  exact eq_sub_iff_add_eq.mp ((g.ins.eq he le_rfl).trans hu)

lemma Steady.d_surj (h : P.Steady n j) {x} (hx : x ∈ P.strip n j) :
    ∃ y ∈ P.B n j, P.d n y = x := by
  refine h.complete.onto (band_complete ..) _
    (fun k le _ h' => ((h k le).reads h').d_mem) ?_ x hx
  intro k le x hx
  obtain ⟨y,hy,e⟩ := (h k le).row_surj (row k x)
  exact ⟨y,hy,(band_step (sub_mem hx ((h k le).reads hy).d_mem)).mpr (by rw [map_sub,e,sub_self])⟩

lemma Good.lift_mem (g : P.Good n j) {x} (hx : x ∈ P.disk j) :
    P.lift n x ∈ P.B n j := by
  obtain ⟨y,hy,rfl⟩ := g.pt_surj hx
  rw [lift,pt,P.c.liftP_pointBar]
  exact nsmul_mem hy _

abbrev fall (P : Picture p) (n : ℕ) := P.c.qdown P.X n.le_succ

lemma Good.fall_step (g : P.Good (n+1) j) (g' : P.Good (n+1) (j+1)) (g'' : P.Good n (j+1))
    {y} (hy : y ∈ P.B (n+1) j) (h : row j (P.d (n+1) y) = 0) :
    P.fall n y ∈ P.B n (j+1) := by
  have hs := (g.reads hy).signal
  obtain ⟨b,hb,e⟩ := g'.pt_surj ((hs.next P.gap g.far).mpr (by rw [h,map_zero]))
  obtain ⟨x,hx,eq⟩ := g.kernel (sub_mem hy (g.dec (Nat.le_succ j) hb)) (by rw [map_sub,e,sub_self])
  have ex : P.d (n+1) (P.ins (n+1) x) ∈ P.strip (n+1) (j+1) := by
    rw [eq,map_sub]
    exact sub_mem ((band_step (g.reads hy).d_mem).mpr h) (g'.reads hb).d_mem
  have fx : P.fall n (P.ins (n+1) x) ∈ P.B n (j+1) := by
    rw [fall,Picture.ins,P.c.qdown_insBar]
    exact g''.ins_mem (g.ins.correct (band_le (by omega) hx) le_rfl ex)
  rw [← sub_add_cancel y b,← eq,map_add]
  exact add_mem fx (g'.down_map g'' _ ▸ ⟨b,hb,rfl⟩)

lemma lift_fall (y : P.Q (n+1)) :
    P.lift n (P.pt (n+1) y) = P.fall n (p^n • y) := by
  have e : P.pt n (P.fall n y) = P.pt (n+1) y := P.c.pointBar_qdown ..
  rw [← e,map_nsmul]
  exact P.c.liftP_pointBar ..

lemma Steady.d_exact (h : P.Steady n j) (k : P.Steady (n+1) j)
    {y} (hy : y ∈ P.B n j) (e : P.d n y = 0) :
    ∃ x ∈ P.disk j, P.lift n x = y := by
  refine h.disk.onto_subgroup h.complete (P.lift n) (fun _ le _ => (h _ le).lift_mem)
    (P.d n).ker (fun x => P.c.dbar_liftP ..) ?_ y e hy
  rintro a le q eq hq
  have m : q ∈ (P.B (n+1) a).map (P.fall n) := by
    rw [fall,(k a le).down_map (h a le)]
    exact hq
  obtain ⟨q,m,rfl⟩ := m
  have d : vdown p n.le_succ (P.d (n+1) q) = 0 :=
    (P.c.dbar_qdown ..).symm.trans eq
  have r := row_down n.le_succ (P.d (n+1) q) a
  rw [d,map_zero] at r
  choose z hz using fun i => (down_eq_zero p n.le_succ).mp (congrFun r.symm i)
  obtain ⟨b,hb,db⟩ := (k a le).row_surj z
  refine ⟨_,(k a le).pt_mem hb,?_⟩
  rw [lift_fall,← map_sub]
  have le' := Nat.le_succ_of_le le
  apply (k a le).fall_step (k _ le') (h _ le') (sub_mem m (nsmul_mem hb _))
  rw [map_sub,map_sub,sub_eq_zero,map_nsmul,map_nsmul,db]
  funext i; simp [hz,nsmul_eq_mul]

lemma Good.lift_kernel_step (g : P.Good (n+1) j)
    {x} (hx : x ∈ P.disk j) (e : P.lift n x = 0) : x ∈ P.disk (j+1) := by
  obtain ⟨y,hy,rfl⟩ := g.pt_surj hx
  rw [lift_fall] at e
  have py : P.pt (n+1) (p^n • y) = 0 :=
    (P.c.pointBar_qdown P.X n.le_succ _).symm.trans ((congrArg _ e).trans (map_zero _))
  obtain ⟨t,ht,h⟩ := g.kernel (nsmul_mem hy _) py
  have z : vdown p n.le_succ t = 0 := by
    apply P.c.insBar_injective P.X n
    rw [← P.c.qdown_insBar,map_zero]
    exact (congrArg _ h).trans e
  have zr := row_down n.le_succ t j
  rw [z,map_zero] at zr
  apply ((g.reads hy).signal.next P.gap g.far).mpr
  funext i
  apply drop_digit
  rw [← Pi.smul_apply,← map_nsmul, ← map_nsmul,← h]
  exact (congrFun (g.ins.eq ht le_rfl) _).trans
    ((D_mulVec_inl ..).trans ((drop_zero p _).mp (congrFun zr.symm _)))

lemma Steady.lift_inj (k : P.Steady (n+1) j) :
    Set.InjOn (P.lift n) (P.disk j) := by
  intro x hx y hy e
  rw [← sub_eq_zero,← map_sub] at e
  apply sub_eq_zero.mp
  refine k.disk.sep _ fun a le => ?_
  induction a,le using Nat.le_induction with
  | base => exact sub_mem hx hy
  | succ a le ih => exact (k a le).lift_kernel_step ih e

end OAI.AlgebraicGeometry.FunctionFieldBSD.Tail.Picture
