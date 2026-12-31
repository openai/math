module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Riser

/-!
# Window depth and shifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP
open Function Studio DC Local
variable {E : Point} {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable (F : Fabric E.R D) (e : ℝ →+o D) {p : ℕ} [Fact p.Prime]

variable {K L : Set D} {a b c d : D} {s t : ℝ}


open Studio.Fabric

namespace Local

variable {F e}

section
variable (ht : 0 ≤ t) (d : D)
variable {r : ℝ}

/-- Reads through the indicated depth (conveniently, works even for negative depth). -/
theorem rf_head (le : s ≤ t) (x : (F.w d).space) :
    (F.rf {e t} d).f x ∈ headKer F e ht d s ↔ x.val ∈ (F.w (d-e s)).space := by
  have hs : 0 ≤ max s 0 := le_max_right ..
  have le' : max s 0 ≤ t := max_le le ht
  rw [headKer_test F e hs le' (min_eq_left le'),winShort,
    To.map_rf,rf_zero,F.den_singleton (map_nonneg e hs)]
  change x.val ∈ (F.w (d-e (max s 0))).space ↔ _
  rcases le_total 0 s with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h,map_zero,sub_zero]
    have j : d ≤ d-e s := le_sub_iff_add_le.mpr (add_le_of_nonpos_right (map_nonpos e h))
    exact iff_of_true x.2 (F.mono j x.2)

theorem head_zero (hs : t ≤ s) (x : F.slot {e t} d) :
    x ∈ headKer F e ht d s ↔ x = 0 := by
  rw [headKer_test F e ht le_rfl (min_eq_right (hs.trans (le_max_left ..)))]
  change ((Covers.refl F _).map d).f x = 0 ↔ _
  rw [Covers.map_self]

theorem head_all (hs : s ≤ 0) (x : F.slot {e t} d) :
    x ∈ headKer F e ht d s := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [rf_head ht d (hs.trans ht)]
  exact F.mono (le_sub_iff_add_le.mpr (add_le_of_nonpos_right (map_nonpos e hs))) x.2

theorem head_anti : Antitone (headKer F e ht d) := by
  intro r s le x hx
  rcases le_total t s with h|h
  · rw [(head_zero ht d h _).mp hx]
    exact zero_mem _
  · obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
    rw [rf_head ht d h] at hx
    rw [rf_head ht d (le.trans h)]
    exact F.mono (sub_le_sub le_rfl (e.monotone' le)) hx

end

variable (F e)

/-- Up shifted by a width. -/
def raise (K : Set D) (d : D) (hs : 0 ≤ s) : F.slot K d ⟶d F.slot K (d+e s) :=
  F.up K (le_add_of_nonneg_right (map_nonneg e hs))

variable {F e} (ht : 0 ≤ t)
variable {r : ℝ}

theorem raise_head (hr : 0 ≤ r) (le : s ≤ t) (x : F.slot {e t} d) :
    (raise F e _ d hr).f x ∈ headKer F e ht _ s ↔ x ∈ headKer F e ht d (s-r) := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [raise,up_rf,rf_head ht _ le, rf_head ht d ((sub_le_self _ hr).trans le),
    map_sub, sub_sub_eq_add_sub]

theorem raise_null (hr : 0 ≤ r) (x : F.slot {e t} d) :
    (raise F e _ d hr).f x = 0 ↔ x ∈ headKer F e ht d (t-r) := by
  rw [← raise_head ht hr le_rfl, head_zero ht _ le_rfl]

theorem head_iff_raise (le : s ≤ t) (x : F.slot {e t} d) :
    x ∈ headKer F e ht d s ↔ (raise F e _ d (sub_nonneg.mpr le)).f x = 0 := by
  rw [raise_null ht,sub_sub_cancel]

theorem head_op {H : Fabric E.R D} (q : F.Op H {e t} a) (le : d+a ≤ c)
    {x} (hx : x ∈ headKer F e ht d s) :
    (q.map le).f x ∈ headKer H e ht c s := by
  rcases le_total t s with h|h
  · rw [(head_zero ht d h _).mp hx,map_zero]; exact zero_mem _
  rw [head_iff_raise ht h,raise] at hx ⊢
  have le' : d+e (t-s)+a ≤ c+e (t-s) := by rw [add_right_comm]; exact add_le_add_left le _
  rw [Op.post_apply, ← q.pre_apply
    (le_add_of_nonneg_right (map_nonneg e (sub_nonneg.mpr h))) le',hx,map_zero]

theorem short_head (hs : 0 ≤ s) (le : s ≤ t) (hr : r ≤ s) (x : F.slot {e t} d) :
    (F.winShort e d hs le).f x ∈ headKer F e hs d r ↔ x ∈ headKer F e ht d r := by
  obtain ⟨x,rfl⟩ := F.rf_surj _ _ x
  rw [winShort,To.map_rf,rf_head hs d hr,rf_head ht d (hr.trans le)]

end Local
namespace Local

variable (n : Pin →+o D) (ht : 0 ≤ t) (U : Spot p)

include ht in
theorem spotCover : F.Covers {timer p n t} {U.stepper n t} := by
  intro d
  rw [F.den_singleton (map_nonneg _ ht), F.den_singleton (map_nonneg _ ht)]
  exact F.mono (sub_le_sub le_rfl (Spot.stepper_mono le_top n ht))

def peek (d : D) : F.slot {timer p n t} d ⟶d F.slot {U.stepper n t} d :=
  (spotCover F n ht U).map d

variable {F n}

theorem peek_head {x : F.slot {timer p n t} d} (h : x ∈ headKer F _ ht d s) :
    (peek F n ht U d).f x ∈ headKer F _ ht d s := by
  rcases le_total t s with i|i
  · rw [(head_zero ht d i _).mp h,map_zero]; exact zero_mem _
  rcases le_total s 0 with j|j
  · exact head_all ht d j _
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ x
  rw [peek,Covers.map_rf, rf_head ht _ i]
  rw [rf_head ht d i] at h
  exact F.mono (sub_le_sub le_rfl (Spot.stepper_mono le_top n j)) h

variable {e}

theorem rf_head_full (x : (F.w d).space) :
    (F.rf {e t} d).f x ∈ headKer F e ht d s ↔ x.val ∈ (F.w (d-e (min s t))).space := by
  rcases le_total s t with le|le
  · rw [rf_head ht d le,min_eq_left le]
  · rw [head_zero ht d le,min_eq_right le,rf_zero,den_singleton _ (map_nonneg _ ht)]

theorem peek_detect (cl : Clear F n) {x : F.slot {timer p n t} d}
    (h : x ∉ headKer F _ ht d s) :
    ∃ w : Face p, ∀ U : Spot p, w ∈ U →
      (peek F n ht U d).f x ∉ headKer F _ ht d s := by
  rcases le_total s 0 with hs|hs
  · exact (h (head_all ht d hs x)).elim
  have hr := le_min hs ht
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ x
  rw [rf_head_full] at h
  simp only [peek,Covers.map_rf,rf_head_full]
  refine Spot.fails (fun U => y.val ∈ (F.w (d-U.stepper n (min s t))).space)
    ?_ ?_ ?_ h
  · simp [Spot.stepper_apply,Spot.tick_apply]
  · intro U V le
    exact fun hy => F.mono (sub_le_sub le_rfl (Spot.stepper_mono le n hr)) hy
  · intro U V dis a b
    have crt := cl.spot dis hr hr
    rw [Spot.stepper_apply,Spot.tick_sup dis,map_add, ← sub_sub,
      ← Spot.stepper_apply, ← Spot.stepper_apply, ← crt.inf_sub_sub]
    exact ⟨a,b⟩

theorem peek_nonzero (cl : Clear F n) {x : F.slot {timer p n t} d}
    (h : x ≠ 0) :
    ∃ w : Face p, ∀ U : Spot p, w ∈ U → (peek F n ht U d).f x ≠ 0 := by
  simpa only [head_zero ht d le_rfl] using
    peek_detect ht cl (mt (head_zero ht d le_rfl x).mp h)

theorem mem_dusk (x : sheet F {e t} d) :
    x ∈ dusk F e ht d s ↔ x.val ∈ headKer F e ht d s := .rfl

theorem dusk_anti : Antitone (dusk F e ht d) :=
  fun _ _ le => Submodule.comap_mono (head_anti ht d le)

theorem dusk_all (hs : s ≤ 0) : dusk F e ht d s = ⊤ :=
  top_unique (fun x _ => head_all ht d hs x.val)

theorem dusk_zero (hs : t ≤ s) : dusk F e ht d s = ⊥ :=
  bot_unique (fun x hx => show x = 0 from Subtype.ext ((head_zero ht d hs x.val).mp hx))

theorem dusk_short (hs : 0 ≤ s) (le : s ≤ t) (x : sheet F {e t} d) :
    x ∈ dusk F e ht d s ↔ (F.winShort e d hs le).cycles 0 x = 0 := by
  rw [mem_dusk,Subtype.ext_iff,Hom.cycles_val]
  exact headKer_at F e hs le x.val

theorem dusk_raise (hs : 0 ≤ s) (x : sheet F {e t} d) :
    x ∈ dusk F e ht d (t-s) ↔ (raise F e _ d hs).cycles 0 x = 0 := by
  rw [mem_dusk,Subtype.ext_iff,Hom.cycles_val]
  exact (raise_null ht hs x.val).symm

include ht in
theorem Spot.focus : Focus F n (⊤ : Spot p) {U.stepper n t} :=
  (Focus.win U ht).mono le_top

namespace Act
variable {G : Globe} (A : Act G F n) (cl : Clear F n)

theorem octave_res (k : Focus F n (⊤ : Spot p) K) (i : F.Covers K L) (d a x) :
    (i.map d).cycles 0 (A.octave cl k d a x) =
      A.octave cl (k.restrict i) d a ((i.map d).cycles 0 x) :=
  Subtype.ext (A.tune_res cl k i d a x.val)

theorem octave_peek (d a x) :
    (peek F n ht U d).cycles 0 (A.octave cl (Focus.timed ht) d a x) =
      A.octave cl (U.focus ht) d a ((peek F n ht U d).cycles 0 x) :=
  A.octave_res cl _ (spotCover F n ht U) d a x

theorem octave_peek_bit_one (d : D) {V} (le : U ≤ V) :
    A.octave cl (U.focus ht) d (ScriptWord.bit V) = 1 := by
  have seen := (F.seen_win (d:=d) (U.stepper n) ht).spot_mono le
  rw [octave,RingHom.comp_apply,tune_bit]
  have eq := cl.proj_id V seen
  change (End.cyclesRing _ _) (cl.proj seen.timer V) = _
  rw [eq,map_one]

theorem octave_peek_bit_zero (d : D) {V} (le : U ≤ Vᶜ) :
    A.octave cl (U.focus ht) d (ScriptWord.bit V) = 0 := by
  have seen := (F.seen_win (d:=d) (U.stepper n) ht).spot_mono le
  rw [octave,RingHom.comp_apply,tune_bit]
  have eq := cl.proj_zero V seen
  change (End.cyclesRing _ _) (cl.proj seen.timer V) = _
  rw [eq,map_zero]

/-- Nonzero action gives visibility in the corner interpolation test,
provided section pens are in the JV regime on every spot. -/
theorem octave_visible
    (high : ∀ V : Spot p,
      (∀ x : sheet F {V.stepper n t} d, p • x = 0) ∧
      ∃ P : Pens Intpt E.R (sheet F {V.stepper n t} d),
        (∀ i m, A.octave cl (V.focus ht) d (ScriptWord.pen i m) = P.run i m) ∧
        JV (E:=E) (V.lens t) P (dusk F _ ht d))
    (a : ScriptWord p) (h : A.octave cl (Focus.timed ht) d a ≠ 0) :
    a.Visible t := by
  have : ∃ x, (A.octave cl (Focus.timed ht) d a x).val ≠ 0 := by
    by_contra! no
    exact h (LinearMap.ext (fun x => Subtype.ext (no x)))
  obtain ⟨x,hx⟩ := this
  obtain ⟨w,nz⟩ := peek_nonzero ht cl hx
  obtain ⟨B,b,loc⟩ := ScriptWord.around.{0} w a
  refine ⟨w,fun U hu => ?_⟩
  let V := B ⊓ U
  have v : w ∈ V := ⟨b,hu⟩
  have le : V ≤ B := inf_le_left
  obtain ⟨kill,P,eq,j⟩ := high V
  refine ⟨V,inf_le_right,v,E,_,inferInstance,inferInstance,P,_,j,kill,?_⟩
  rw [← loc (A.octave cl (V.focus ht) d) _
      (fun _ i => octave_peek_bit_one ht V A cl d (le.trans i))
      (fun _ i => octave_peek_bit_zero ht V A cl d (le.trans i)) eq]
  intro e
  apply nz V v
  rw [← Hom.cycles_val,A.octave_peek,e,LinearMap.zero_apply]
  rfl

theorem octave_air (k : Focus F n (⊤ : Spot p) K) (d) :
    Stalks.Air (A.octave cl k d) := by
  let m := (End.cyclesRing (F.slot K d) 0).comp (Op.diagRing d)
  have air := A.air cl k
  exact ⟨fun a => (air.comm a).imp fun _ h b i => (h b i).map m,
    fun U => (air.idem U).map m⟩

theorem octave_up (k : Focus F n (⊤ : Spot p) K) (le : c ≤ d) (a x) :
    (F.up K le).cycles 0 (A.octave cl k c a x) =
      A.octave cl k d a ((F.up K le).cycles 0 x) :=
  Subtype.ext (A.tune_up cl k le a x.val)

theorem octave_head (a) {x : sheet F {U.stepper n t} d} (hx : x ∈ dusk F _ ht d s) :
    A.octave cl (U.focus ht) d a x ∈ dusk F _ ht d s := by
  rw [mem_dusk] at hx ⊢
  rw [octave_val, recv,RingHom.comp_apply,tune_eq]
  exact head_op ht (A.radio cl (U.focus ht) a) (add_zero d).le hx
