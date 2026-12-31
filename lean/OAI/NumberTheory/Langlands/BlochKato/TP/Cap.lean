module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.CapCut

/-!
# Actions on caps and their speed bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]
variable {S T : List (ℝ →+o D)}
variable {K L : Set D} {a b c d : D} {s t : ℝ}

namespace Studio.Fabric
omit [IsOrderedAddMonoid D]

def CapSeen (S : List (ℝ →+o D)) (K : Set D) (d : D) : Prop :=
  ∀ t, 0 ≤ t → F.Seen e (panes S K t) d

theorem capSeen_of_mem {e : ℝ →+o D} (he : e ∈ S) : F.CapSeen e S K d :=
  fun _ ht => F.seen_of_mem e ht (mem_panes.mpr (.inr ⟨_,he,rfl⟩))

end Studio.Fabric
namespace Studio.Fabric

theorem capRegular_cons (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t)) (hs : 0 ≤ s) :
    F.CapRegular (e::S) K (e s) := by
  refine F.capRegular_of_guards (e::S) (T:=S) (by simp_all)
    (fun _ ht => (reg _ ht).monic hs) hs ?_
  intro f h hn
  rw [(List.mem_cons.mp h).resolve_right hn]
  exact F.guard_mem (Set.mem_insert ..) (map_nonneg e hs)

end Studio.Fabric

namespace Local.Lit

variable {F e}

section
variable (l : Lit p F e) (h : F.CapSeen e S K d)

def capActAux (r : Light p) : End (F.cap S K d) :=
  F.capLift S K d (fun t ht => (l.act (h t ht) r).comp (F.capEval S K d t ht)) (by
    intro s t hs i x
    simp only [Hom.comp_f,LinearMap.comp_apply]
    rw [l.natural _ (h _ hs) le_rfl (F.panesTo S K d hs i),
      F.capEval_short S K d hs i])

theorem aux_eval (t) (ht : 0 ≤ t) (r) (x) :
    (F.capEval S K d t ht).f ((l.capActAux h r).f x) =
    (l.act (h t ht) r).f ((F.capEval S K d t ht).f x) := by
  rw [capActAux,F.capEval_lift,Hom.comp_f,LinearMap.comp_apply]

def capAct : Light p →+* End (F.cap S K d) where
  toFun := l.capActAux h
  map_one' := by ext; simp [aux_eval]
  map_mul' _ _ := by ext; simp [aux_eval]
  map_zero' := by ext; simp [aux_eval]
  map_add' _ _ := by ext; simp [aux_eval]

theorem capAct_eval (t) (ht : 0 ≤ t) (r) (x) :
    (F.capEval S K d t ht).f ((l.capAct h r).f x) =
    (l.act (h t ht) r).f ((F.capEval S K d t ht).f x) :=
  l.aux_eval h t ht r x

def capActBy (r : Light p) : Fabric.CapBy (l.capAct h r) where
  stage t ht := l.act (h t ht) r
  eval t ht := l.capAct_eval h t ht r

theorem cap_nat (h' : F.CapSeen e T L c) (j : F.CapTo S K d T L c) (r) (x) :
    j.map.f ((l.capAct h r).f x) = (l.capAct h' r).f (j.map.f x) := by
  ext t ht
  obtain ⟨s,hs,i⟩ := j.step t ht
  rw [capAct_eval,j.eval_map hs ht i,capAct_eval,j.eval_map hs ht i]
  exact l.natural (h _ hs) (h' _ ht) j.le i _ _

theorem cap_up (h' : F.CapSeen e S K c) (i : d ≤ c) (r) (x) :
    (F.capUp S K i).f ((l.capAct h r).f x) =
      (l.capAct h' r).f ((F.capUp S K i).f x) :=
  l.cap_nat h h' (F.capUpTo S K i) r x

theorem cap_slot (src : F.Seen e K d) (r) (x) :
    (F.slotCap S K d).f ((l.act src r).f x) =
      (l.capAct h r).f ((F.slotCap S K d).f x) := by
  ext t ht
  rw [capAct_eval,F.capEval_slot,F.capEval_slot]
  apply l.res

end

theorem Comm.cap {e' : ℝ →+o D} {l : Lit p F e} {m : Lit p F e'}
    (c : l.Comm m) (h : F.CapSeen e S K d) (h' : F.CapSeen e' S K d) (r r') :
    Commute (l.capAct h r) (m.capAct h' r') := by
  unfold Commute SemiconjBy
  ext x t ht
  simp only [Hom.mul_f,LinearMap.comp_apply,capAct_eval]
  rw [← LinearMap.comp_apply, ← Hom.mul_f,(c (h _ ht) (h' _ ht) r r').eq,
    Hom.mul_f,LinearMap.comp_apply]

def capOne (l : Lit p F e) (K : Set D) (d : D) :
    Light p →+* End (F.cap [e] K d) :=
  l.capAct (F.capSeen_of_mem (List.mem_cons_self ..))

theorem capOne_eval (l : Lit p F e) (K : Set D) (d : D) (t) (ht : 0 ≤ t) (r) (x) :
    (F.capEval [e] K d t ht).f ((l.capOne K d r).f x) =
      (l.sat K d ht r).f ((F.capEval [e] K d t ht).f x) :=
  l.capAct_eval (F.capSeen_of_mem (List.mem_cons_self ..)) t ht r x

namespace Speed

open Studio.Fabric
variable {l : Lit p F e} (h : l.Speed)
include h

theorem cap_send (K) (d) (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ x : Ray p, x ∈ U → s ≤ x.h * tv b) (x) :
    (F.capEval [e] K d s hs).f ((l.capOne K d (U.ind * Light.teich b)).f x) = 0 := by
  rw [capOne_eval,h.sat_send K d U b hb hs hu]
  erw [Hom.zero_f,LinearMap.zero_apply]
  rfl

theorem cap_send_res (seen : F.CapSeen e S K d)
    (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ x : Ray p, x ∈ U → s ≤ x.h * tv b) (x) :
    (F.capRes S (Set.subset_insert (e s) K) d).f
      ((l.capAct seen (U.ind * Light.teich b)).f x) = 0 := by
  ext t ht
  rw [map_zero,capEval_res,capAct_eval]
  have hm := subset_panes S (insert (e s) K) t (Set.mem_insert (e s) K)
  have vis := F.seen_of_mem (d:=d) e hs hm
  have j := F.to_res (Set.singleton_subset_iff.mpr hm) d
  rw [l.res _ vis (panes_mono S (Set.subset_insert ..) t)]
  obtain ⟨y,eq⟩ := j.same_surj ((F.res (panes_mono S (Set.subset_insert (e s) K) t) d).f
    ((F.capEval S K d t ht).f x))
  rw [← eq,← l.natural (F.seen_win e hs) vis le_rfl j, show l.act (F.seen_win (d:=d) e hs) = l.win d hs from rfl,
    h.send d U b hb hs hu]
  simp

theorem cap_proInj (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t))
    (seen : F.CapSeen e (e :: S) K d) (b : TiltO p) (hb : b ≠ 0) :
    (l.capActBy seen (Light.teich b)).ProInj := by
  intro s hs
  let t := s + tv b
  have i : s ≤ t := le_add_of_nonneg_right (tv_nonneg b)
  have ht := hs.trans i
  refine ⟨t,i,fun x hx => ?_⟩
  let L := panes S K t
  have hu : ∀ x : Ray p, x ∈ (⊤ : Sector p) → x.h * tv b ≤ t - s := by
    intro x _
    unfold t; rw [add_sub_cancel_left]
    exact mul_le_of_le_one_left (tv_nonneg b) x.h_le_one
  have eq := h.sat_ker (reg t ht) ⊤ b hb hs i hu x hx
  rw [Sector.ind_top,map_one,Hom.one_f,LinearMap.id_apply] at eq
  have j : F.To (insert (e s) L) d (panes (e::S) K s) d := by
    rw [panes_cons]
    refine ⟨le_rfl, ?_⟩
    rw [F.den_insert (map_nonneg e hs),F.den_insert (map_nonneg e hs)]
    exact sup_le_sup_left (F.panesTo S K d hs i).den _
  change ((F.shortenTo e L d hs i).trans j).map.f _ = 0
  erw [← (F.shortenTo e L d hs i).map_trans j,eq,map_zero]

theorem cap_injective (reg : F.RadReg e K) (d) (b : TiltO p) (hb : b ≠ 0) :
    Injective (l.capOne K d (Light.teich b)).f :=
  CapBy.inj _ (h.cap_proInj (S:=[]) (fun _ _ => reg)
    (F.capSeen_of_mem (List.mem_cons_self ..)) b hb)

theorem cap_image_res (reg : ∀ t, 0 ≤ t → F.RadReg e (panes S K t))
    (seen : F.CapSeen e (e :: S) K d)
    (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ s)
    (x : F.cap (e :: S) K d)
    (hx : (F.capRes (e :: S) (Set.subset_insert (e s) K) d).f x = 0) :
    ∃ y, (l.capAct seen (Light.teich b)).f y = (l.capAct seen U.ind).f x := by
  refine CapBy.image _ (h.cap_proInj reg seen b hb) _ ?_
  intro t ht
  obtain ⟨x,rfl⟩ := ((F.capRegular_cons e reg hs).ses d).ex x |>.mp hx
  rw [capAct_eval,capEval_up]
  let L := panes S K t
  let c := d - e s
  have le : c ≤ d := sub_le_self d (map_nonneg e hs)
  let z := (F.capEval (e::S) K c t ht).f x
  let w := (F.up (insert (e t) L) le).f z
  change ∃ y, (l.sat L d ht (Light.teich b)).f y = (l.sat L d ht U.ind).f w
  rcases le_total s t with i|i
  · exact h.sat_image U b hb hs i hu w ((F.shortenTo e L d hs i).ker_gen
      (Set.mem_insert ..) (map_nonneg e hs) z)
  · have : w = 0 := (F.guard_mem (Set.mem_insert ..) (map_nonneg e ht)).zero le
      ((add_le_add le_rfl (e.monotone' i)).trans (sub_add_cancel ..).le) z
    exact ⟨0,by simp [this]⟩

theorem cap_image (reg : F.RadReg e K)
    (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ s)
    (x : F.cap [e] K d) (hx : (F.capEval [e] K d s hs).f x = 0) :
    ∃ y, (l.capOne K d (Light.teich b)).f y = (l.capOne K d U.ind).f x := by
  have j : F.To (panes [e] K s) d (insert (e s) K) d := .refl ..
  refine h.cap_image_res (S:=[]) (fun _ _ => reg)
    (F.capSeen_of_mem (List.mem_cons_self ..)) U b hb hs hu x ?_
  rw [F.capRes_eq _ _ hs j,hx,map_zero,map_zero]

omit h in
theorem cycle_lift {X Y : DC R} (f : X ⟶d Y) (hinj : Injective f.f)
    (i : ℤ) (z : Y.cycles i) (h : ∃ x, f.f x = z) :
    ∃ x, f.cycles i x = z := by
  obtain ⟨x,hx⟩ := h
  have : x ∈ X.cycles i := by
    constructor
    · apply hinj
      rw [← f.p_f,hx,z.2.1]
    · apply hinj
      rw [← f.d_f,hx,map_zero,z.2.2]
  exact ⟨⟨x,this⟩,Subtype.ext hx⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem sat_image_cycles (reg : F.RadReg e K) (i : ℤ)
    (surj : ∀ {u v} (hu : 0 ≤ u) (huv : u ≤ v),
      Surjective ((F.shortenTo e K d hu huv).map.cycles i))
    (U : Sector p) (b : TiltO p) (hb : b ≠ 0)
    (hs : 0 ≤ s) (hle : s ≤ t)
    (hu : ∀ x : Ray p, x ∈ U → x.h * tv b ≤ s)
    (x : (F.slot (insert (e t) K) d).cycles i)
    (hx : (F.shortenTo e K d hs hle).map.f x = 0) :
    ∃ y, (l.sat K d (hs.trans hle) (Light.teich b)).cycles i y =
      (l.sat K d (hs.trans hle) U.ind).cycles i x := by
  have ht := hs.trans hle
  obtain ⟨z,rfl⟩ := F.capEval_cycles_surj [e] K d i (fun hu huv => surj hu huv) t ht x
  have hz : (F.capEval [e] K d s hs).f z = 0 := by
    rw [← F.capEval_short [e] K d hs hle]
    exact hx
  obtain ⟨y,hy⟩ := cycle_lift _ (h.cap_injective reg d b hb) i
    ((l.capOne K d U.ind).cycles i z) (by
      rw [Hom.cycles_val]
      exact h.cap_image reg U b hb hs hu z.1 hz)
  have hy' : (l.capOne K d (Light.teich b)).f y = (l.capOne K d U.ind).f z :=
    congrArg Subtype.val hy
  refine ⟨(F.capEval [e] K d t ht).cycles i y,Subtype.ext ?_⟩
  simp only [Hom.cycles_val]
  rw [← capOne_eval,← capOne_eval,hy']
