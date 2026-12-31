module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DyeCast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Alit

/-!
# Two-cut guards through wide PP tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Lens DC Filter Bar

variable {R : Type} [Ring R]

lemma cycle_decomp {C : DC R} {V W : C.Sub} (i : ℤ)
    (h : (V ⊓ W).cx.Van (i+1)) :
    (V.space ⊔ W.space) ⊓ C.cycles i ≤
      (V.space ⊓ C.cycles i) ⊔ (W.space ⊓ C.cycles i) := by
  rintro x ⟨hx,hp,hc⟩
  change C.p i x = x at hp
  change C.d x = 0 at hc
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,add_eq_zero_iff_eq_neg] at hc
  have dy : C.d y ∈ (V ⊓ W).space :=
    ⟨V.d_mem hy, hc ▸ W.space.neg_mem (W.d_mem hz)⟩
  obtain ⟨⟨u,hu⟩,e⟩ := (DC.van_iff _ _).mp h
    ((V ⊓ W).cx.p _ ⟨_,dy⟩) ((V ⊓ W).cx.pp_self _ _)
    ((V ⊓ W).cx.p_cycle _ (Subtype.ext (C.dd _)))
  have eu : C.d (C.p i u) = C.d (C.p i y) := by
    have e' : C.d u = C.p (i+1) (C.d y) := congrArg Subtype.val e
    rw [C.dp,C.dp,e',C.pp_self]
  refine Submodule.mem_sup.mpr ⟨C.p i (y-u), ⟨V.p_mem _ (V.space.sub_mem hy hu.1),
    C.pp_self .., ?_⟩, C.p i (u+z), ⟨W.p_mem _ (W.space.add_mem hu.2 hz),
    C.pp_self .., ?_⟩, ?_⟩
  · change C.d _ = 0
    rw [map_sub,map_sub,eu,sub_self]
  · change C.d _ = 0
    rw [map_add,map_add,eu,C.dp,C.dp,hc,map_neg,neg_add_cancel]
  · rwa [← map_add, ← add_assoc, sub_add_cancel]

lemma Fabric.monic_meet {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
    {F : Fabric R D} {a b : D} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.Monic {a} b ↔ Meet F.w a b := by
  refine ⟨fun h d => ?_, fun h => monic_singleton_left hb ha h.symm⟩
  have k := (F.monic_iff hb _).mp h (d+a+b)
  rwa [F.den_singleton ha,F.den_singleton ha,add_sub_cancel_right,
    add_sub_cancel_right,add_right_comm,add_sub_cancel_right] at k

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
local notation "D" => Twist P S

variable {M : Type} [AddCommGroup M] [Module R M]

/-- Guard PP criterion at wide widths. -/
def Bar.Tone (t : Bar P S B) (X : D → Submodule R M) (a b c : D) : Prop :=
  ∀ d, t.bed.Wide (d+c-a-b) →
    t.sat X d ≤ t.sat X (d+c-a) ⊔ t.sat X (d+c-b)

variable {t : Bar P S B} {X : Twist P S → Submodule R M}
  {F : Fabric R (Twist P S)} {s : Score (Twist P S)} {f : T R M ⟶d F.A}
  {a b c : Twist P S}

lemma Bar.Dye.monic (h : t.Dye X F s f) (hx : t.Seed X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    F.Monic {a} b ↔ Meet (t.sat X) a b := by
  rw [Fabric.monic_meet ha hb]
  refine ⟨fun m d x hmem => ?_, fun m => (h.lift hx).meet _ _ m⟩
  have e := (h.reveals hx).eta_w
  exact (e _ _).mp (m d ⟨(e _ _).mpr hmem.1,(e _ _).mpr hmem.2⟩)

lemma Bar.Dye.guard (h : t.Dye X F s f) (hx : t.Seed X)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t.Tone X a b c) : F.Guard {a,b} c := by
  refine ⟨hc, fun d => ?_⟩
  rw [F.den_insert ha,F.den_singleton hb]
  change (F.w d).space ≤ (_ ⊔ _ : F.A.Sub).space
  rw [DC.Sub.sup_space]
  apply h.sup hx
  filter_upwards [h.loud.late_wide hx.ok.bed (d+c-a-b)] with u hu
  simpa only [add_right_comm _ u, sub_eq_add_neg] using ht (d+u)
    (by simpa only [sub_eq_add_neg,add_right_comm _ u] using hu)

lemma Bar.Dye.tone (h : t.Dye X F s f) (hx : t.Seed X) (al : F.Alit t.bed)
    (ha : 0 ≤ a) (hm : F.Monic {a} b) (hg : F.Guard {a,b} c) :
    t.Tone X a b c := by
  intro d wd
  have hb := hm.nonneg
  have he : F.w (d+c-a) ⊓ F.w (d+c-b) = F.w (d+c-a-b) := by
    have m := (Fabric.monic_meet ha hb).mp hm
    simpa only [sub_add_cancel,show d+c-a-b+a = d+c-b by
      rw [sub_right_comm, sub_add_cancel]] using
      (m.symm.eq F.mono hb ha (d+c-a-b)).symm
  apply (Submodule.map_le_map_iff_of_injective (show Function.Injective (f.f.comp (eta R M))
    from h.inj.comp (eta_inj R M)) _ _).mp
  have e := (h.reveals hx).W
  rw [Submodule.map_sup, ← e, ← e, ← e]
  refine le_trans ?_ (cycle_decomp _ (by rw [he]; exact al.wide wd _ (by decide)))
  refine inf_le_inf ?_ le_rfl
  have k := hg.le d
  rw [F.den_insert ha,F.den_singleton hb] at k
  rw [← DC.Sub.sup_space]
  exact k

lemma Bar.Dye.alit (h : t.Dye X F s f) (hx : t.Seed X)
    (crt : ∀ i a b, a ⊓ b = 0 → t.Tone X (mark i a) (mark i b) 0) :
    F.Alit t.bed where
  ok := hx.ok.bed
  pos := h.pos
  covered := by
    intro i a b hab
    have ha : 0 ≤ a := hab ▸ inf_le_left
    have hb : 0 ≤ b := hab ▸ inf_le_right
    have L : (0 : D) ≤ mark i a := mark_nonneg.mpr ha
    have R : (0 : D) ≤ mark i b := mark_nonneg.mpr hb
    have m : Meet F.w (mark i a) (mark i b) :=
      (h.lift hx).meet _ _ (hx.sat_mark_meet i ha hb hab)
    refine ⟨L,R,fun d => (m.eq F.mono L R d).symm, fun d => ?_⟩
    refine le_antisymm (sup_le (F.mono (sub_le_self _ L)) (F.mono (sub_le_self _ R))) ?_
    have k := (h.guard hx L R le_rfl (crt i a b hab)).le d
    rwa [add_zero,F.den_insert L,F.den_singleton R] at k
  wide {d} wd := by
    refine h.van hx d (fun e he eq i a b hab => ?_)
    have we : t.bed.Wide e := wd.of_le eq (fun j _ => hx.ok.bed.w_mono he j)
    rw [Cover,sup_comm]
    have e1 : e + mark i a + mark i b - mark i a = e + mark i b := by
      rw [add_right_comm,add_sub_cancel_right]
    have k := crt i a b hab (e + mark i a + mark i b) (by rwa [add_zero,e1,add_sub_cancel_right])
    rwa [add_zero,e1,add_sub_cancel_right] at k

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
