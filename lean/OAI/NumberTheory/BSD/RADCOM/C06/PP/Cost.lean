module
public import OAI.NumberTheory.BSD.RADCOM.C06.PP.Transport
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# Numerical tests on representations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.PP

open OAI.NumberTheory.HeckeWeil.AR Sheet

set_option autoImplicit false

variable {Q : Shape} {C D : Sheet} {X Y Z : Tree Q}

namespace Rep
variable {a b c : Rep Q C} {m n : Q.Lane → C.Arr}

variable [C.Length]

theorem cost_nonneg (a : Rep Q C) (t) : 0 ≤ a.cost t :=
  (a.eval t.wire).len_nonneg

theorem Valid.cost_le (ha : a.Valid) (t) : a.cost t ≤ (a.obj t.src).rk :=
  (ha.eval t.wire).src ▸ (a.eval t.wire).len_le_src

theorem cost_zero (a : Rep Q C) (ha : a.Valid)
    (h : ∀ x, (a.ob x).rk = 0) (t) : a.cost t = 0 := by
  have hz (X) : (a.obj X).rk = 0 := by
    induction X <;> simp [*]
  exact le_antisymm ((ha.cost_le t).trans_eq (hz _)) (a.cost_nonneg t)

theorem Hom.cost_eq (h : a.Hom b m) (ha : a.Valid) (hb : b.Valid)
    (hi : ∀ x, (m x).Iso) (t) : a.cost t = b.cost t := by
  have q := congrArg len (h.ext_nat ha hb t.wire)
  rw [(extend_iso hi _).epi.len_comp, (extend_iso hi _).mono.len_comp] at q
  · exact q.symm
  · rw [(ha.eval _).tgt, (h.ext_on _).src]
  · rw [(h.ext_on _).tgt, (hb.eval _).src]

omit [C.Length] in
theorem Valid.cost_map_len [D.Length] (ha : a.Valid) (F : C.Map D) [F.Total] (t) :
    (a.map F).cost t = len (F.arr (a.eval t.wire)) := by
  have q := congrArg len (ha.links_comm F t.wire)
  rw [Map.Link.isIso _ |>.epi.len_comp, Map.Link.isIso _ |>.mono.len_comp] at q
  · exact q
  · simp [(ha.eval _).tgt]
  · simp [((ha.map F).eval _).src]

theorem len_cut_of_rk [D.Length] [C.Reg]
    (F : C.Map D) [F.Total] [F.PP] (k : ℝ) (h : ∀ S, (F.ob S).rk = k * S.rk)
    {X : C.Ob} {U : C.Cut} (hU : U ≤ X.full) :
    len (F.cut U) = k * len U := by
  rw [← Ob.rk_sub hU, ← h]
  conv_lhs => rw [← Ob.im_incl hU]
  rw [F.cut_imT, Arr.len_im, (F.mono_arrT (X.mono_incl U)).len_eq, F.src_arr]
  rfl

theorem Valid.cost_map_cut [D.Length] (ha : a.Valid)
    (F : C.Map D) [F.Total] [F.PP] (k : ℝ)
    (h : ∀ (X : C.Ob) U, U ≤ X.full → len (F.cut U) = k * len U)
    (t) : (a.map F).cost t = k * a.cost t := by
  rw [ha.cost_map_len]
  simpa [F.cut_imT, cost] using h _ _ (a.eval t.wire).im_le_full

theorem Valid.cost_map [D.Length] [C.Reg] (ha : a.Valid)
    (F : C.Map D) [F.Total] [F.PP] (k : ℝ)
    (h : ∀ S, (F.ob S).rk = k * S.rk)
    (t) : (a.map F).cost t = k * a.cost t :=
  ha.cost_map_cut F k (fun _ _ => len_cut_of_rk F k h) t

theorem cost_shortExact (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hm : a.Hom b m) (hn : b.Hom c n)
    (hs : ∀ x, ShortExact (m x) (n x)) (t) :
    a.cost t + c.cost t ≤ b.cost t := by
  have ss := extend_shortExact hs t.src
  have st := extend_shortExact hs t.tgt
  have eq := (extend n t.tgt).len_map_add (U := (b.eval t.wire).im) (by
    rw [(hn.ext_on _).src, ← (hb.eval _).tgt]
    apply Arr.im_le_full)
  rw [← Arr.im_comp, ← hn.ext_nat hb hc, Arr.len_im,
    ss.epi.len_comp ((hn.ext_on _).tgt.trans (hc.eval _).src.symm)] at eq
  unfold cost
  rw [← Arr.len_im (b.eval t.wire), ← eq, add_comm]
  gcongr
  rw [← st.mono.len_comp ((ha.eval t.wire).tgt.trans (hm.ext_on _).src.symm)]
  rw [← Arr.len_im]
  apply len_mono
  apply le_inf
  · rw [← hm.ext_nat ha hb]
    apply Arr.im_comp_le_im
  · rw [← st.eq]
    apply Arr.im_comp_le_im

omit [C.Length] in
theorem extend_span (hm : a.Hom c m) (hn : b.Hom c n)
    (h : ∀ x, (m x).im ⊔ (n x).im = (c.ob x).full) (X) :
    (extend m X).im ⊔ (extend n X).im = (c.obj X).full := by
  induction X with
  | leaf x => simpa using h x
  | plus _ _ ih jh =>
    simp only [extend, obj, Arr.im_plus, (hm.ext_on _).tgt, (hn.ext_on _).tgt]
    rw [← Ob.box_sup, ih, jh, Ob.box_full_full]

theorem cost_span (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hm : a.Hom c m) (hn : b.Hom c n)
    (h : ∀ x, (m x).im ⊔ (n x).im = (c.ob x).full) (t) :
    c.cost t ≤ a.cost t + b.cost t := by
  change len ((c.eval t.wire).map (c.eval t.wire).src.full) ≤ _
  rw [(hc.eval _).src, ← extend_span hm hn h, Arr.map_sup,
    ← Arr.im_comp, ← Arr.im_comp, hm.ext_nat ha hc, hn.ext_nat hb hc]
  exact (Cut.len_sup_le _ _).trans (add_le_add
    (Arr.len_comp_le_right _ _) (Arr.len_comp_le_right _ _))

theorem Valid.cost_plus (ha : a.Valid) (hb : b.Valid) (t) :
    (a ⊞ b).cost t = a.cost t + b.cost t :=
  le_antisymm
    (cost_span ha hb (ha.plus hb) (ha.inl hb) (ha.inr hb)
      (fun _ => Ob.sup_im_inl_inr _ _) t)
    (cost_shortExact ha (ha.plus hb) hb (ha.inl hb) (ha.snd hb)
      (fun _ => Ob.shortExact_inl_snd _ _) t)

theorem cost_copair (ha : a.Valid) (hb : b.Valid) (hc : c.Valid)
    (hm : a.Hom c m) (hn : b.Hom c n)
    (h : ∀ x, ((m x).copair (n x)).Iso) (t) :
    c.cost t = a.cost t + b.cost t :=
  ((hm.copair hn ha hb).cost_eq (ha.plus hb) hc h t).symm.trans (ha.cost_plus hb t)

theorem rk_of_cost {d : Rep Q D} [D.Length]
    {k : ℝ} (h : ∀ t, d.cost t = k * a.cost t) (X : Tree Q) :
    (d.obj X).rk = k * (a.obj X).rk := by
  simpa [cost] using h ⟨X, X, .id X⟩

end Rep

end OAI.NumberTheory.BSD.RADCOM.C06.PP
