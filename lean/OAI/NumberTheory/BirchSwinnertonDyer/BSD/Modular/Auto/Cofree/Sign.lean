module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Cofree.Kernel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.Ihara
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Auto.CoeffAPI

/-!
# Duality, trace surjectivity and new vectors with sign

We use the crossing kernel to transpose the trace-pair problem into
old-vector injectivity. The kernel of the trace pair then inherits
divisibility and averaging by abstract arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open OnePoint
open scoped MatrixGroups

namespace BSD.Modular.Auto.Cofree

open Filter

variable {K : Level} {p q : Nat.Primes}



private lemma sub_iw (hq : K q = ⊤) : K.update q (iw q) ≤ K :=
  Level.update_le.mpr ⟨by simp [hq], fun _ _ => le_rfl⟩

lemma weyl_safe (h3 : q ≠ prime3) : weyl q ∈ safe :=
  by rw [← here_weylLocal]; exact here_safe h3 _

namespace C

variable (t : Packet p) (hk : Nice K) (z : PMod p)

lemma tr_left (h3 : q ≠ prime3) (hq : K q = ⊤) :
    trK q (C t (hk.iwahori h3) z) = C t hk z := by
  rw [trK_eq_sum]
  refine V.ext fun Q => ?_
  rw [V.sum_apply]
  exact trace_left t hk z _ (sub_iw hq) (Level.iw_reps hq) Q

lemma tr_right (h3 : q ≠ prime3) (hq : K q = ⊤) (Q) :
    trK q (C t (hk.iwahori h3) z Q) = C t hk z Q := by
  rw [trK_eq_sum]
  exact trace_right t hk z _ (sub_iw hq) (Level.iw_reps hq) Q

lemma weyl_left (h3 : q ≠ prime3) (hq : K q = iw q) (Q) :
    C t hk z (Q.shift (weyl q)) = weyl q • C t hk z Q := by
  rw [shift t hk z (Level.weyl_normalizer hq) (weyl_safe h3), inv_smul_eq_iff]
  exact (H.central _).weyl_weyl q |>.symm


lemma tr_weyl_right (h3 : q ≠ prime3) (hq : K q = ⊤) (Q) :
    trK q (weyl q • C t (hk.iwahori h3) z Q) =
      C t hk z (Q.shift (weyl q)) := by
  rw [← weyl_left t _ z h3 (by simp),tr_right t hk z h3 hq]

lemma adjoint (h3 : q ≠ prime3) (hq : K q = ⊤) :
    hecke q (C t hk z) = V.map (hecke q) (C t hk z) := by
  let f : H t →+ H t := (trK q).comp (act (weyl q))
  have hf (x : H t) : f x = trK q (weyl q • x) := rfl
  have hw : weyl q • C t hk z = V.map f (C t (hk.iwahori h3) z) :=
    V.ext fun Q => (tr_weyl_right t hk z h3 hq Q).symm
  have hm : HereMap q (V.map f) :=
    fun _ x => rfl
  rw [← ((fixed_left t hk z).fixedAt hq).trK_weyl_eq,hw,← hm.map_trK,
    tr_left t hk z h3 hq]
  refine V.ext fun Q => ?_
  rw [V.map_apply,V.map_apply,hf]
  exact ((fixed_right t hk z Q).fixedAt hq).trK_weyl_eq

lemma adjoint_pow (h3 : q ≠ prime3) (hq : K q = ⊤) (n : ℕ) :
    (t.diff q ^ n) (C t hk z) = V.map (t.diff q ^ n) (C t hk z) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    have hm : HereMap q (V.map (t.diff q ^ n : AddMonoid.End (H t))) :=
      fun _ _ => rfl
    conv_lhs => rw [pow_succ',end_mul_apply,ih,Packet.diff_apply,← hm.map_hecke,
      ← map_zsmul,← map_sub, adjoint t hk z h3 hq]
    refine V.ext fun Q => ?_
    rw [V.map_apply,V.map_apply,V.sub_apply,V.map_apply,V.zsmul_apply,pow_succ]
    rfl

lemma range_finite : Set.Finite (Set.range (C t hk z)) := by
  obtain ⟨m,hz⟩ := z.exists_killed
  refine (H.finite_fixed_killed t K m).subset ?_
  rintro _ ⟨Q,rfl⟩
  exact ⟨fixed_right t hk z Q,killed_right t hk z hz Q⟩


lemma localized : Localized t (C t hk z) := by
  have hf := range_finite t hk z
  have hall : ∀ᶠ q in cofinite, ∀ x ∈ Set.range (C t hk z),
      ∃ n : ℕ, (t.diff q ^ n) x = 0 :=
    hf.eventually_all.mpr fun x _ => H.localized x
  filter_upwards [K.full,eventually_cofinite_ne prime3,hall] with q hq h3 h
  have ev : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Set.range (C t hk z), (t.diff q ^ n) x = 0 := by
    refine hf.eventually_all.mpr fun x hx => ?_
    obtain ⟨n,hn⟩ := h x hx
    filter_upwards [eventually_ge_atTop n] with m hm
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm,pow_add,end_mul_apply,hn,map_zero]
  obtain ⟨n,hn⟩ := ev.exists
  refine ⟨n,?_⟩
  rw [adjoint_pow t hk z h3 hq]
  exact V.ext fun Q => hn _ ⟨Q,rfl⟩

/-- A dual symbol from any functional. -/
lemma dual (f : H t →+ PMod p) :
    ∃ x : H t, Fixed K x ∧ cut .A x = V.map f (C t hk z) := by
  obtain ⟨m,hz⟩ := z.exists_killed
  exact ((is_partial t hk z).map f).lift hk
    (V.fixed_map f (fixed_left t hk z)) (pow_ne_zero m p.property.ne_zero)
    (by rw [← map_nsmul,killed t hk z hz,map_zero])
    ((localized t hk z).map (Eventually.of_forall fun _ _ _ => rfl))

end C

/-! ## Pair surjectivity -/

variable {t : Packet p}

private lemma vanish_C (hk : Nice K) (h3 : q ≠ prime3) (hq : K q = ⊤)
    (m : ℕ) (f g : H t →+ PMod p)
    (h : ∀ x, Fixed (K.update q (iw q)) x → m • x = 0 →
      f (trK q x) + g (trK q (weyl q • x)) = 0)
    (z : PMod p) (hz : m • z = 0) :
    ∀ Q, f (C t hk z Q) = 0 ∧ g (C t hk z Q) = 0 := by
  obtain ⟨x,hx,hf⟩ := C.dual t hk z f
  obtain ⟨y,hy,hg⟩ := C.dual t hk z g
  have hall (Q) := h _ (C.fixed_right t (hk.iwahori h3) z Q)
    (C.killed_right t _ z hz Q)
  simp only [C.tr_right t hk z h3 hq,C.tr_weyl_right t hk z h3 hq] at hall
  have rel : x + weyl q • y = 0 := by
    apply cut_injective .A
    rw [map_add,cut_translate _ (weyl_safe h3),hf,hg,map_zero]
    exact V.ext hall
  obtain ⟨rfl,rfl⟩ := H.ihara_pair (hx.fixedAt hq) (hy.fixedAt hq) rel
  rw [map_zero] at hf hg
  exact fun Q => ⟨V.ext_iff.mp hf.symm Q,V.ext_iff.mp hg.symm Q⟩

private lemma vanish_total (hk : Nice K) (m : ℕ) (f : H t →+ PMod p)
    (h : ∀ z : PMod p, m • z = 0 → ∀ Q, f (C t hk z Q) = 0)
    {x : H t} (hx : Fixed K x) (hz : m • x = 0) :
    f x = 0 := by
  obtain ⟨n,d,hd⟩ := K.reps ⊤
  rw [← reconstruct hk hd hx,map_sum]
  exact Finset.sum_eq_zero fun _ _ => h _ (by rw [← map_nsmul,hz,map_zero]) _


private lemma mem_test (S : AddSubgroup (H t × H t)) (x y : H t)
    (h : ∀ f g : H t →+ PMod p,
      (∀ a b, (a,b) ∈ S → f a + g b = 0) → f x + g y = 0) :
    (x,y) ∈ S := by
  let d := QuotientAddGroup.mk' S
  suffices d (x,y) = 0 from (QuotientAddGroup.eq_zero_iff _).mp this
  by_contra hn
  obtain ⟨i,hi⟩ := H.primary x
  obtain ⟨j,hj⟩ := H.primary y
  have hz : (p : ℕ)^(i+j) • d (x,y) = 0 := by
    rw [← map_nsmul,pow_add]
    have e : ((p : ℕ)^i * (p : ℕ)^j) • (x,y) = 0 := Prod.ext
      (show ((p : ℕ)^i * (p : ℕ)^j) • x = 0 by rw [mul_comm,mul_smul,hi,smul_zero])
      (show ((p : ℕ)^i * (p : ℕ)^j) • y = 0 by rw [mul_smul,hj,smul_zero])
    rw [e,map_zero]
  obtain ⟨F,hF⟩ := PMod.detect ⟨_,hz⟩ hn
  let f := (F.comp d).comp (AddMonoidHom.inl _ _)
  let g := (F.comp d).comp (AddMonoidHom.inr _ _)
  have he (a b) : f a + g b = F (d (a,b)) := by
    change F (d (a,0)) + F (d (0,b)) = _
    rw [← map_add, ← map_add]
    simp
  apply hF
  rw [← he]
  exact h f g fun a b hab => by
    rw [he, show d (a,b) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hab, map_zero]

theorem trace_pair (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = ⊤)
    {x y : H t} (hx : Fixed K x) (hy : Fixed K y)
    {m : ℕ} (hmx : m • x = 0) (hmy : m • y = 0) :
    ∃ z : H t, Fixed (K.update q (iw q)) z ∧ m • z = 0 ∧
      trK q z = x ∧ trK q (weyl q • z) = y := by
  let S : AddSubgroup (H t) := {
    carrier := {z | Fixed (K.update q (iw q)) z ∧ m • z = 0}
    zero_mem' := ⟨.zero,smul_zero _⟩
    add_mem' h h' := ⟨h.1.add h'.1, by rw [smul_add,h.2,h'.2,add_zero]⟩
    neg_mem' h := ⟨h.1.neg, by rw [smul_neg,h.2,neg_zero]⟩ }
  let u : H t →+ H t := trK q
  let π := u.prod (u.comp (act (weyl q)))
  suffices (x,y) ∈ S.map π by
    obtain ⟨z,hz,he⟩ := this
    exact ⟨z,hz.1,hz.2,congrArg Prod.fst he,congrArg Prod.snd he⟩
  refine mem_test _ _ _ fun f g h => ?_
  have hc := nice_center hk
  have hqc : K.center q = ⊤ := by simp [hq]

  have hv := vanish_C hc h3 hqc m f g (fun z hz hm =>
    h _ _ ⟨z,⟨hz.mono (Level.update_mono K.le_center le_rfl),hm⟩,rfl⟩)
  rw [vanish_total hc m f (fun z hz Q => (hv z hz Q).1) (hx.center x.central) hmx,
    vanish_total hc m g (fun z hz Q => (hv z hz Q).2) (hy.center y.central) hmy, add_zero]


/-! ## New kernel -/

section

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]

/-- Index the two traces by a Bool. -/
private def compTr (q : Nat.Primes) (i : Bool) : AddMonoid.End M :=
  if i then trK q * act (weyl q) else trK q

private lemma compTr_false (q) (x : M) :
    compTr q false x = trK q x := rfl

private lemma compTr_true (q) (x : M) :
    compTr q true x = trK q (weyl q • x) := rfl

private lemma new_iff (hq : K q = iw q) {x : M} (hx : Fixed K x) :
    NewAt q x ↔ ∀ i, compTr q i x = 0 := by
  refine ⟨fun hn => ?_,fun h => ⟨hx.fixedAt hq,h false,h true⟩⟩
  rintro (_|_)
  · exact hn.tr
  · exact hn.trW

private lemma compTr_fixed (hq : K q = iw q) {x : M} (hx : Fixed K x) (i) :
    Fixed (K.update q ⊤) (compTr q i x) := by
  have hx' : Fixed ((K.update q ⊤).update q (iw q)) x := by simpa [Level.update_eq hq]
  cases i
  · exact hx'.trK
  · exact (hx'.weyl (by simp)).trK

private lemma compTr_away (i) {g : G} (hg : g q = 1) (x : M) :
    compTr q i (g • x) = g • compTr q i x := by
  have h : LocalOp q (compTr (M := M) q i) := by
    unfold compTr
    split
    · exact (localOp_trK q).mul (localOp_weyl q)
    · exact localOp_trK q
  exact h.away hg x

end

private lemma compTr_surj (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    (x : Bool → H t) (hx : ∀ i, Fixed (K.update q ⊤) (x i))
    (m : ℕ) (hm : ∀ i, m • x i = 0) :
    ∃ z : H t, Fixed K z ∧ m • z = 0 ∧ ∀ i, compTr q i z = x i := by
  obtain ⟨z,hz,hmz,hf,ht⟩ := trace_pair ((update_le_neat ⊤ h3).mpr hk) h3 (by simp)
    (hx false) (hx true) (hm false) (hm true)
  rw [Level.update_update, Level.update_eq hq] at hz
  refine ⟨z,hz,hmz,?_⟩
  rintro (_|_)
  · rw [compTr_false,hf]
  · rw [compTr_true,ht]

theorem divisible_new (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    {x : H t} (hx : Fixed K x) (hn : NewAt q x) :
    ∃ y, Fixed K y ∧ NewAt q y ∧ (p : ℕ) • y = x := by
  obtain ⟨y,hy,he⟩ := divisible hk hx
  obtain ⟨z,hz,h0,ht⟩ := compTr_surj hk h3 hq (fun i => compTr q i y)
    (compTr_fixed hq hy) p (fun i => by
      rw [← map_nsmul,he,(new_iff hq hx).mp hn])
  refine ⟨y-z,hy.sub hz, (new_iff hq (hy.sub hz)).mpr (fun i => ?_), ?_⟩
  · rw [map_sub,ht,sub_self]
  · rw [smul_sub,he,h0,sub_zero]

private lemma retraction_new (t : Packet p) (hk : K ≤ neat)
    (h3 : q ≠ prime3) (hq : K q = iw q) :
    ∃ P : H t →+ H t, (∀ x, Fixed K (P x) ∧ NewAt q (P x)) ∧
      ∀ x, Fixed K x → NewAt q x → P x = x := by
  let S : AddSubgroup (H t) := {
    carrier := {x | Fixed K x ∧ NewAt q x}
    zero_mem' := ⟨.zero,.zero⟩
    add_mem' hx hy := ⟨hx.1.add hy.1,hx.2.add hy.2⟩
    neg_mem' hx := ⟨hx.1.neg,hx.2.neg⟩ }
  have hp (x : S) : ∃ n : ℕ, (p : ℕ)^n • x = 0 := by
    obtain ⟨n,hn⟩ := H.primary x.val
    exact ⟨n,Subtype.ext hn⟩
  have hd (x : S) : ∃ y, (p : ℕ) • y = x := by
    obtain ⟨y,hf,hn,he⟩ := divisible_new hk h3 hq x.property.1 x.property.2
    exact ⟨⟨y,hf,hn⟩,Subtype.ext he⟩
  obtain ⟨P,hP⟩ := extend_divisible (divisible_of_p hp hd)
    S.subtype Subtype.val_injective (AddMonoidHom.id _)
  exact ⟨S.subtype.comp P, fun x => (P x).property,
    fun x hf hn => congrArg Subtype.val (hP ⟨x,hf,hn⟩)⟩

private lemma lift_traces (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    (a : H t →+ H t) (ha : ∀ x, Fixed (K.update q ⊤) (a x)) :
    ∃ c : H t →+ H t, (∀ x, Fixed K (c x)) ∧
      (∀ x i, compTr q i (c x) = a (compTr q i x)) ∧
      (∀ x, (∀ i, compTr q i x = 0) → c x = 0) := by
  obtain ⟨P,hP,idP⟩ := retraction_new t hk h3 hq
  have uniq {x y : H t} (fx : Fixed K x) (fy : Fixed K y)
      (he : ∀ i, compTr q i x = compTr q i y) (hx : P x = 0) (hy : P y = 0) :
      x = y := by
    have hn := (new_iff hq (fx.sub fy)).mpr (fun i => by rw [map_sub,he,sub_self])
    rw [← sub_eq_zero, ← idP _ (fx.sub fy) hn, map_sub,hx,hy,sub_self]
  have lift (x : H t) : ∃ y, Fixed K y ∧ (∀ i, compTr q i y = a (compTr q i x)) ∧
      P y = 0 := by
    obtain ⟨z,hz,-,he⟩ := compTr_surj hk h3 hq (fun i => a (compTr q i x))
      (fun _ => ha _) 0 (fun _ => zero_smul ..)
    obtain ⟨hf,hn⟩ := hP z
    exact ⟨z-P z,hz.sub hf,fun i => by rw [map_sub,he,(new_iff hq hf).mp hn,sub_zero],
      by rw [map_sub,idP _ hf hn,sub_self]⟩
  choose c fc hc zc using lift
  have add (x y) : c (x+y) = c x + c y :=
    uniq (fc _) ((fc x).add (fc y)) (fun i => by simp [hc])
      (zc _) (by simp [zc])
  refine ⟨AddMonoidHom.mk' c add,fc,hc,fun x hx => ?_⟩
  exact uniq (fc x) .zero (fun i => by simp [hc,hx]) (zc x) P.map_zero

variable {ι : Type*} [Fintype ι] {f : ι → G}

private lemma deck_comm {M : Type*} [AddCommGroup M] [DistribMulAction G M]
    (hd : Deck K.sub f) (c : M → M) (hc : ∀ x, Fixed K (c x))
    (i : ι) {x : M} (hx : Fixed K x) :
    f i • (∑ j, f j • c ((f j)⁻¹ • x)) =
      ∑ j, f j • c ((f j)⁻¹ • f i • x) := by
  obtain ⟨e,he⟩ := hd.perm i
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv e _ _ (fun j => ?_)
  rw [← mul_smul, ← coset_smul_eq (hc _) (he j),
    coset_smul_eq (hx.translate (hd.normal i)) (coset_inv (he j) (hd.normal _))]
  rw [mul_inv_rev,mul_smul,inv_smul_smul]

theorem average_new (t : Packet p) (hk : K ≤ neat) (hc : K.Centered)
    (h3 : q ≠ prime3) (hq : K q = iw q)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) (ha : ∀ i, f i q = 1) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x) ∧ NewAt q (d x)) ∧
      ∀ x, Fixed K x → NewAt q x → ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  obtain ⟨b,fb,hb⟩ := average t hk hc hd hf
  obtain ⟨a,fa,avg⟩ := average t ((update_le_neat ⊤ h3).mpr hk)
    (hc.update LocalLevel.top_centered) (hd.update ⊤ ha) hf
  obtain ⟨c,fc,hc',zc⟩ := lift_traces hk h3 hq a fa
  let Q : H t →+ H t := {
    toFun x := ∑ j, f j • c ((f j)⁻¹ • x)
    map_zero' := by simp
    map_add' _ _ := by simp [smul_add, Finset.sum_add_distrib] }
  have Qfix (x) : Fixed K (Q x) :=
    Fixed.sum (fun i _ => (fc _).translate (hd.normal i))
  have hm (j : ι) : (f j)⁻¹ q = 1 := by simp [ha]
  have Qt {x} (hx : Fixed K x) (i) : compTr q i (Q x) = compTr q i x := by
    dsimp only [Q,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    simp only [map_sum, compTr_away i (ha _), hc', compTr_away i (hm _)]
    exact avg _ (compTr_fixed hq hx i)
  have Qz {x} (hx : Fixed K x) (hn : NewAt q x) : Q x = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zc,smul_zero]
    exact fun i => by rw [compTr_away i (hm j), (new_iff hq hx).mp hn, smul_zero]
  have comm (i) {x} (hx : Fixed K x) : f i • Q x = Q (f i • x) :=
    deck_comm hd c fc i hx
  refine ⟨b - Q.comp b, fun x => ?_, fun x hx hn => ?_⟩
  · have h := (fb x).sub (Qfix (b x))
    exact ⟨h,(new_iff hq h).mpr fun i => by rw [map_sub,Qt (fb x),sub_self]⟩
  · simp only [AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,smul_sub,
      comm _ (fb _), Finset.sum_sub_distrib, ← map_sum, hb x hx, Qz hx hn, sub_zero]


/-! ## Sign -/

private def proj (q : Nat.Primes) (s : ℤ) : H t →+ H t where
  toFun x := half t • (x + s • (weyl q • x))
  map_zero' := by simp
  map_add' _ _ := by
    rw [smul_add (weyl q),smul_add s,add_add_add_comm,smul_add]

private lemma proj_apply (q : Nat.Primes) (s : ℤ) (x : H t) :
    proj q s x = half t • (x + s • (weyl q • x)) := rfl

private lemma sign_apply {s : ℤ} (hs : s = 1 ∨ s = -1) (x : H t) :
    s • s • x = x := by
  rcases hs with rfl | rfl <;> simp

private lemma proj_id {s : ℤ} (hs : s = 1 ∨ s = -1) {x : H t}
    (he : weyl q • x = s • x) : proj q s x = x := by
  rw [proj_apply,he,sign_apply hs,half_add_self]

private lemma proj_ok (hq : K q = iw q) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {x : H t} (hx : Fixed K x) (hn : NewAt q x) :
    Fixed K (proj q s x) ∧ NewAt q (proj q s x) ∧ weyl q • proj q s x = s • proj q s x := by
  rw [proj_apply]
  refine ⟨(hx.add ((hx.weyl hq).smul s)).smul _, (hn.add (hn.weyl.smul s)).smul _,?_⟩
  rw [smul_comm (weyl q),smul_add (weyl q),smul_comm (weyl q),
      x.central.weyl_weyl,smul_comm s,smul_add s,sign_apply hs,add_comm]

theorem divisible_sign (hk : K ≤ neat) (h3 : q ≠ prime3) (hq : K q = iw q)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {x : H t}
    (hx : Fixed K x) (hn : NewAt q x) (he : weyl q • x = s • x) :
    ∃ y, Fixed K y ∧ NewAt q y ∧ weyl q • y = s • y ∧ (p : ℕ) • y = x := by
  obtain ⟨y,hy,hny,rfl⟩ := divisible_new hk h3 hq hx hn
  obtain ⟨h,h',h''⟩ := proj_ok hq hs hy hny
  exact ⟨_,h,h',h'',by rw [← map_nsmul,proj_id hs he]⟩

theorem average_sign (t : Packet p) (hk : K ≤ neat) (hc : K.Centered)
    (h3 : q ≠ prime3) (hq : K q = iw q)
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : Deck K.sub f) (hf : ∀ i, f i ∈ neat.sub) (ha : ∀ i, f i q = 1) :
    ∃ d : H t →+ H t, (∀ x, Fixed K (d x) ∧ NewAt q (d x) ∧ weyl q • d x = s • d x) ∧
      ∀ x, Fixed K x → NewAt q x → weyl q • x = s • x →
        ∑ i, f i • d ((f i)⁻¹ • x) = x := by
  obtain ⟨d,fd,hd⟩ := average_new t hk hc h3 hq hd hf ha
  refine ⟨(proj q s).comp d, fun x => proj_ok hq hs (fd x).1 (fd x).2,
    fun x hx hn he => ?_⟩
  have comm (i) (y : H t) : f i • proj q s y = proj q s (f i • y) := by
    have hw : weyl q • f i • y = f i • weyl q • y := (localOp_weyl q).away (ha i) y
    rw [proj_apply,proj_apply,smul_comm (f i),smul_add (f i),smul_comm (f i),hw]
  simp only [AddMonoidHom.comp_apply,comm,← map_sum,hd x hx hn,proj_id hs he]

end BSD.Modular.Auto.Cofree

end OAI.NumberTheory.BirchSwinnertonDyer
