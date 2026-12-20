module
public import OAI.NumberTheory.BSD.RADCOM.Mix.Restore
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Core
import OAI.NumberTheory.BSD.RADCOM.Pencil.Push
import OAI.NumberTheory.BSD.RADCOM.Pencil.Cover
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.Mix.Width
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Linear
import OAI.NumberTheory.BSD.RADCOM.Cat.ImageAdd
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Countable
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic

namespace OAI.NumberTheory.BSD.RADCOM.Mix.Restoration
open Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped RealInnerProductSpace

section Chain

variable {C : Sheet}

private lemma map_ker_le {a b c d : C.Arr}
    (h : d ⊚ a = c ⊚ b) (hbd : b.tgt = c.src) :
    b.map a.ker ≤ c.ker := by
  change _ ≤ c.comap ⊥
  rwₒ [← Arr.map_le_iff_le_comap, ← Arr.map_comp, ← h, Arr.map_comp, Arr.map_ker, Arr.map_bot]

private lemma exists_monic [C.Length] [C.Ranked] {I : Type} [Countable I]
    (X : I → C.Ob) (σ : I → I) (p : I → ℂ → C.Arr)
    (ty : ∀ i x, p i x :ₒ X i ⟶ X (σ i))
    (comm : ∀ i x y, p (σ i) x ⊚ p i y = p (σ i) y ⊚ p i x)
    (mono : ∀ i x y, x ≠ y → (p i x).ker ⊓ (p i y).ker = ⊥) :
    ∃ x, ∀ i, (p i x).Mono := by
  classical
  let S (i : I) (s : Finset ℂ) := s.sup (fun y => (p i y).ker)
  have inst i x : (p i x).ker ≤ (X i).full := by wt
  have ind i x (s : Finset ℂ) (hx : x ∉ s) : (p i x).ker ⊓ S i s = ⊥ := by
    induction s using Finset.induction_on generalizing i with
    | empty => simp [S]
    | @insert y s _ ih =>
      simp only [Finset.mem_insert, not_or] at hx
      rw [eq_bot_iff, ← mono i x y hx.1]
      refine le_inf inf_le_left ?_
      change _ ≤ (p i y).comap ⊥
      rwₒ [← Arr.map_le_iff_le_comap]
      have transport z : (p i y).map (p i z).ker ≤ (p (σ i) z).ker :=
        map_ker_le (comm i y z) (by wt)
      rw [← ih (σ i) hx.2]
      refine le_inf (((p i y).map_mono inf_le_left).trans (transport x))
        (((p i y).map_mono inf_le_right).trans ?_)
      dsimp only [S]
      rw [Finset.sup_insert, Arr.map_sup, Arr.map_ker, bot_sup_eq, Arr.map_finset_sup]
      exact Finset.sup_le fun z hz => (transport z).trans
        (Finset.le_sup (f := fun t => (p (σ i) t).ker) hz)
  have lenS i (s : Finset ℂ) : ∑ x ∈ s, len (p i x).ker = len (S i s) := by
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, ih, ← len_val, ind i x s hx, Cut.len_bot, zero_add]
      simp [S]
  have sum i : Summable (fun x => len (p i x).ker) :=
    summable_of_sum_le (fun x => Cut.len_nonneg _) (c := len (X i).full) fun s =>
      (lenS i s).trans_le (len_mono (Finset.sup_le fun x _ => inst i x))
  have count := Set.countable_iUnion fun i => (sum i).countable_support
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  have ex {s : Set ℂ} (hs : s.Countable) : sᶜ.Nonempty :=
    Set.nonempty_compl.mpr fun e => Set.not_countable_univ (α := ℂ) (e ▸ hs)
  obtain ⟨x,hx⟩ := ex count
  refine ⟨x, fun i => Cut.len_eq_zero.mp ?_⟩
  by_contra h
  exact hx (Set.mem_iUnion.mpr ⟨i,h⟩)

variable [C.Linear ℂ]

attribute [local wt] Arr.src_smul Arr.tgt_smul

private lemma le_ker_smul (t : C.Arr) (x : ℂ) : t.ker ≤ (x • t).ker := by
  rw [← Arr.sca_comp x rfl, Arr.ker_comp (by simp)]
  exact Arr.ker_le_comap ..

private lemma monic_combo {s t : C.Arr} (hst : s.Par t)
    (h : s.ker ⊓ t.ker = ⊥) (x y : ℂ) (hne : x ≠ y) :
    (s + x • t).ker ⊓ (s + y • t).ker = ⊥ := by
  have sub : (s + x • t) - (s + y • t) = (x-y) • t := by
    rw [Arr.sub_smul]
    refine Arr.ext (by wt) (by wt) fun a => ?_
    rwₒ [Arr.sub_apply, Arr.sub_apply, Arr.add_apply, Arr.add_apply]
    abel
  have ht := (Arr.le_ker_sub (s + x • t) (s + y • t)).trans (le_ker_smul _ (x-y)⁻¹)
  rw [sub, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at ht
  rw [eq_bot_iff, ← h]
  refine le_inf ?_ ht
  have hs : (s + x • t) - x • t = s := by
    refine Arr.ext (by wt) (by wt) fun a => ?_
    rwₒ [Arr.sub_apply, Arr.add_apply, add_sub_cancel_right]
  exact (le_inf inf_le_left (ht.trans (le_ker_smul _ x))).trans
    ((Arr.le_ker_sub ..).trans (congrArg Arr.ker hs).le)

private lemma combo_comm {f g s t s' t' : C.Arr} (x : ℂ) (p : s.Par t) (q : s'.Par t')
    (a : s ⊚ f = g ⊚ s') (b : t ⊚ f = g ⊚ t') :
    (s + x • t) ⊚ f = g ⊚ (s' + x • t') := by
  rwₒ [Arr.add_comp, Arr.comp_add, Arr.smul_comp, Arr.comp_smul, a, b]

end Chain

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    {b : Frame a} {Q P D : HMat ℕ} [W.Here] [M.Laws]

private lemma int_pen (hP : b.OK P) (hQ : b.OK Q) (s) :
    W.Integral (M.obj b P) (M.obj b Q) (((M.pen b).push W.η).map P Q s) :=
  W.integral (M.bundle hP) (M.bundle hQ) ((M.pen b).map_on ..) rfl

private lemma restoring [T.Laws] [M.Action] [M.Energy] [W.Linear ℂ]
    (hb : b.Valid) (hD : D.Step) (hon : D.On b.aux) (hz : ⟪D,b.gram⟫ = 0) :
    ∃ r : HMat ℕ → W.G.Arr,
      (∀ {u}, b.OK u → W.Isom (M.obj b u) (M.obj b (u+D)) (r u)) ∧
      ∀ {u d m}, b.Fits u d → LitMult.Adm d m →
        r u ⊚ M.mult b u d m = M.mult b (u+D) d m ⊚ r (u-d) := by
  obtain ⟨s,t,hst⟩ := Tower.exists_pencil (T := T) hD
  have hw := hD.width hon
  let F := (M.pen b).push W.η
  let I := {u // b.OK u}
  have : Countable I := Set.countable_coe_iff.mpr
    (HMat.countable_allowed.mono (s₁ := {u | b.OK u}) fun _ h => h.allowed)
  let p u x := F.map u (u+D) s + (x : ℂ) • F.map u (u+D) t
  have PI {u} (h : b.OK u) x : W.Integral _ _ (p u x) :=
    (int_pen M h (h.add_aux hw) s).add ((int_pen M h (h.add_aux hw) t).smul x)
  have lex (i : I) : F.LexAt i.val D s t := by
    refine ((M.ex hb).pushT W.η).lexAt (i.property.mem M) ?_ hD hst
    change D.On (M.pen b).supp
    rw [M.supp hb]
    exact hon.mono Finset.subset_union_right
  obtain ⟨x,mx⟩ : ∃ x, ∀ i : I, (p i.val x).Mono := by
    refine exists_monic (fun i : I => F.obj i.val)
      (fun i => ⟨_, i.property.add_aux hw⟩) (fun i => p i.val)
      (fun i x => (PI i.property x).on) ?_ ?_
    · intro i x y
      have st :
          F.map (i.val+D) (i.val+D+D) t ⊚ F.map i.val (i.val+D) s =
          F.map (i.val+D) (i.val+D+D) s ⊚ F.map i.val (i.val+D) t :=
        Arr.ext (by wt) (by wt) (lex i).comm
      apply combo_comm x (by wt) (by wt)
      · exact (combo_comm y (by wt) (by wt) rfl st).symm
      · exact (combo_comm y (by wt) (by wt) st.symm rfl).symm
    · intro i
      apply monic_combo (by wt)
      rwₒ [← Arr.ker_pair]
      exact (lex i).mono
  refine ⟨fun u => p u x, ?_, ?_⟩
  · intro u hu
    have hv := hu.add_aux hw
    have hr : W.r (M.obj b (u+D)) = W.r (M.obj b u) := by
      rw [M.rank hu, M.rank hv, hon.restr_add_right hb.disj]
    refine (PI hu x).isom ((mx ⟨u,hu⟩).iso_of_le ?_) ?_
    · change (p u x).tgt.rk ≤ (p u x).src.rk
      rw [(PI hu x).on.tgt, (PI hu x).on.src]
      exact hr.le
    · rw [(M.semi hu).eq, (M.semi hv).eq, hu.energy_add_aux hon, hz, add_zero, hr]
  · intro u d m hf hm
    have e (w) (h : w ∈ T.H D) :
        F.map u (u+D) w ⊚ M.mult b u d m =
        M.mult b (u+D) d m ⊚ F.map (u-d) (u-d+D) w := by
      rw [sub_add_eq_add_sub]
      exact M.mult_natural hf (hf.add_aux hw) hm (by simpa)
    exact combo_comm x (by wt) (by wt) (e s hst.left) (e t hst.right)

private lemma reach_add [T.Laws] [M.Action] [M.Energy] [W.Linear ℂ] [Pen.Steps] [BackAPI]
    {u : HMat ℕ} (hQ : b.OK Q) (hu : b.OK u)
    (hD : D.Step) (hon : D.On b.aux) (hz : ⟪D,b.gram⟫ = 0) (hle : u ≤ Q) :
    ∃ s, M.Reaches b Q (u+D) s := by
  classical
  obtain ⟨r, iso, comm⟩ := restoring M hQ.valid hD hon hz
  obtain ⟨ι,hι,w,hw,gen⟩ := ((M.ex hQ.valid).pushT W.η).exists_gen
    (hu.mem M) (hQ.mem M) hle
  let L i := W.η.arr ((M.pen b).map u Q (w i))
  let f i := L i ⊚ (r u).inv
  have IL i : W.Integral (M.obj b u) (M.obj b Q) (L i) :=
    int_pen M hu hQ (w i)
  have If i : W.Integral (M.obj b (u+D)) (M.obj b Q) (f i) :=
    (IL i).comp (iso hu).inv.toIntegral
  have onL i := (IL i).on
  have onf i := (If i).on
  have ru := (iso hu).on
  refine ⟨Finset.univ.image fun i => (f i).back, ?_, ?_, ?_, ?_⟩
  · intro _ h; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    exact (onf i).back
  · intro _ h; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    rw [Arr.front_back]
    exact If i
  · intro _ d m h hq hp hm; obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp h
    have hy : b.Fits u d := by simpa using hp.add_aux (hD.width hon).neg
    have e : (r u).map (M.mult b u d m).im = (M.mult b (u+D) d m).im := by
      rw [← Arr.im_comp, comm hy hm, (iso hy.sub).iso.epi.im_comp]
      rw [(iso hy.sub).on.tgt, src_mult, sub_add_eq_add_sub]
    have tm w := M.mult_on b w d m
    rw [short, short]
    rw [Arr.map_le_iff_le_comap (by
      exact (Arr.ker_le_full _).trans (by rw [(onf i).back.src, (tm Q).back.src])),
      ← (tm _).perp_im, ← (tm _).perp_im, ← (onf i).perp_map]
    rwₒ [Ob.perp_le_perp_iff]
    dsimp only [f, L]
    rwₒ [Arr.map_comp, ← e, ← Arr.map_comp _ (r u), (iso hu).iso.inv_comp, Ob.map_id,
      inf_eq_left.mpr (by wt),
      ← Arr.im_comp, M.mult_natural hy hq hm (hw i), Arr.im_comp]
    exact Arr.map_le_im ..
  · intro U hU hker
    let Y := W.η.ob (M.obj b Q)
    rw [eq_bot_iff, ← Y.perp_full, Ob.le_perp_iff le_rfl hU]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := gen y hy
    refine Cut.sum_mem _ (fun i _ => ?_)
    have hk := hker (f i).back (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [← (onf i).perp_im, Ob.le_perp_iff (by wt) hU] at hk
    dsimp only [f] at hk
    rw [(iso hu).inv.iso.epi.im_comp (by wt)] at hk
    exact hk (Arr.mem_im.mpr ⟨x i, by rw [(onL i).src]; exact hx i, rfl⟩)

public theorem restoration [Pen.Steps] [BackAPI] : RestorationThm where
  restores M _ _ _ lin := by
    obtain ⟨_⟩ := lin
    constructor
    intro b Q P D hQ hP hD hon hz hle
    simpa only [sub_add_cancel] using reach_add M hQ (hP.sub_aux (hD.width hon)) hD hon hz hle

end OAI.NumberTheory.BSD.RADCOM.Mix.Restoration
