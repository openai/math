module

public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.TwistPlace
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Admissible
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.BArr
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.Global

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
open Sheet Filter Topology Classical

variable {ι : Type*} {U : Ultrafilter ι} {g : ι → Ground}

@[expose] public def Exhaust (U : Ultrafilter ι) (g : ι → Ground) : Prop :=
  ∀ F : NF, ∀ᶠ i in U, ↑F ≤ g i

lemma Exhaust.bill (h : Exhaust U g) (d : Bill) : ∀ᶠ i in U, d.Over (g i) :=
  d.exists_over.elim fun F hF => (h F).mono fun _ => hF.mono

lemma Exhaust.mold (h : Exhaust U g) {X : Mold} (hx : X.Good ⊤) :
    ∀ᶠ i in U, X.Good (g i) := by
  obtain ⟨F,hF⟩ := hx.eventually.exists
  exact (h F).mono fun _ => hF.mono

lemma Exhaust.mat (h : Exhaust U g) {X Y : Mold} {A : X.Mat Y} (ha : A.Global ⊤) :
    ∀ᶠ i in U, A.Global (g i) := by
  obtain ⟨F,hF⟩ := ha.eventually.exists
  exact (h F).mono fun _ => hF.mono

/-! ## Twists -/

lemma bill_place {W : Coh} {k : Ground} (T : W.Twist k)
    (d : Bill) (pos : 0 < d) :
    ∃ v : W.Place, d.Over k →
      v.weight = d.deg ∧ ∀ t, v.line t = T.line (t • d) := by
  by_cases over : d.Over k
  · refine ⟨.basic d.deg (fun t => T.line (t • d)) ?_ ?_ ?_ ?_ ?_ ?_, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · simpa using Bill.deg_strictMono pos
    · simp
    · exact fun s t => by rw [add_smul, T.line_add (over.smul s) (over.smul t)]
    · exact fun t => T.isLine (over.smul t)
    · exact fun {s t} h =>
        T.monotone (over.smul s) (over.smul t) (smul_le_smul_of_nonneg_right h pos.le)
    · exact fun t => by rw [T.d_line (over.smul t), Bill.deg_smul, mul_comm]
  · exact ⟨T.rpPlace none, fun h => (over h).elim⟩

variable [Small.{1} ι] [UPTheory]
  {W : ι → Coh} [∀ i, (W i).Core] {V : Coh} [V.Core]
  (L : Ultra U W V) [L.BundleLaws]

section Twist

omit [∀ i, (W i).Core]

variable [L.FractionLaws] [L.PlaceLaws]
  (hg : Exhaust U g) (T : ∀ i, (W i).Twist (g i))

include hg

omit [V.Core] [L.BundleLaws] in
lemma exists_bill_place (d : Bill) (hd : 0 < d) :
    ∃ v w, L.Lines v w ∧
      ∀ᶠ i in U, ∀ t, (v i).line t = (T i).line (t • d) := by
  choose v hv using fun i => bill_place (T i) d hd
  obtain ⟨w, hw⟩ := PlaceLaws.exists_lines (L := L) v d.deg
    ((hg.bill d).mono fun i h => (hv i h).1)
  exact ⟨v, w, hw, (hg.bill d).mono fun i h => (hv i h).2⟩

lemma exists_bill_pass (d : Bill) : ∃ b, L.Pass (fun i => (T i).line d) 1 b := by
  have h (e : Bill) (he : 0 ≤ e) (t : ℝ) : ∃ b, L.Pass (fun i => (T i).line (t • e)) 1 b := by
    rcases he.eq_or_lt with rfl | pos
    · simp only [smul_zero, Twist.line_zero]
      exact ⟨1, L.passLaw.pass_one⟩
    · obtain ⟨v, w, hl, hev⟩ := L.exists_bill_place hg T e pos
      exact ⟨_, (hl.pass t).congr (hev.mono fun i hi => hi t)⟩
  obtain ⟨b,hb⟩ := h d⁺ (posPart_nonneg _) 1
  obtain ⟨c,hc⟩ := h d⁻ (negPart_nonneg _) (-1)
  simp only [one_smul, neg_smul] at hb hc
  have p := L.passLaw.pass_mul hb hc
  rw [one_mul] at p
  refine ⟨_, p.congr ?_⟩
  filter_upwards [hg.bill d⁺, hg.bill (-d⁻)] with i h₁ h₂
  rw [Pi.mul_apply, ← (T i).line_add h₁ h₂, ← sub_eq_add_neg, posPart_sub_negPart]

lemma bill_cover_neg {d e : Bill} (hd : d < 0) (he : e < 0) (de : d ⊔ e = 0) {b c}
    (pd : L.Pass (fun i => (T i).line d) 1 b)
    (pe : L.Pass (fun i => (T i).line e) 1 c) :
    (V.incl b 1).im ⊔ (V.incl c 1).im = (1 : V.C.Ob).full := by
  obtain ⟨v,w,p,h⟩ := L.exists_bill_place hg T (-d) (neg_pos.mpr hd)
  obtain ⟨v',w',p',h'⟩ := L.exists_bill_place hg T (-e) (neg_pos.mpr he)
  rw [← BundleLaws.unique (p.pass (-1)) pd (h.mono fun i hi => by simp [hi]),
      ← BundleLaws.unique (p'.pass (-1)) pe (h'.mono fun i hi => by simp [hi])]
  have hw : w.Coprime w' := by
    apply PlaceLaws.coprime p p'
    filter_upwards [h, h', hg.bill d, hg.bill e] with i h h' hd he
    intro s t hs ht
    simp only [Place.power, Place.incoming, Tensor.id_one, mul_one, h, h', neg_smul_neg]
    apply (T i).cover (hd.smul s) (he.smul t)
    ext r x
    have dx : d.fn r x ⊔ e.fn r x = 0 := congrArg (fun bill : Bill => bill x) de
    simp only [Bill.sup_apply, Bill.smul_apply, smul_eq_mul, Bill.zero_apply]
    rcases max_eq_iff.mp dx with ⟨z, h⟩ | ⟨z, h⟩ <;> rw [z] at h ⊢
    · simpa using mul_nonpos_of_nonneg_of_nonpos ht h
    · simpa using mul_nonpos_of_nonneg_of_nonpos hs h
  simpa only [Place.power, Place.incoming, Tensor.id_one, mul_one] using
    hw zero_le_one zero_le_one

lemma exists_twist :
    ∃ S : V.Twist ⊤, ∀ d, L.Pass (fun i => (T i).line d) 1 (S.line d) := by
  choose b p using L.exists_bill_pass hg T
  let a (d) : L.BLink := ⟨_, _, _, p d⟩
  have zero : b 0 = 1 := BundleLaws.unique (p 0) L.passLaw.pass_one (by simp)
  refine ⟨⟨b, ?_, zero, ?_, ?_, ?_, ?_⟩, p⟩
  · exact fun {d} _ => ⟨(a d).bundle_tgt, (a d).eta_tgt⟩
  · intro d e _ _
    have h := L.passLaw.pass_mul (p d) (p e)
    rw [one_mul] at h
    refine BundleLaws.unique (p _) h ?_
    filter_upwards [hg.bill d, hg.bill e] with i hd he using (T i).line_add hd he
  · intro d e _ _ de
    apply (a d).below (a e) rfl
    filter_upwards [hg.bill d, hg.bill e] with i hd he using (T i).monotone hd he de
  · intro d _
    apply tendsto_nhds_unique (BundleLaws.d (a d))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hg.bill d] with i hd using ((T i).d_line hd).symm
  · intro d e _ _ de
    have hd : d ≤ 0 := de ▸ le_sup_left
    have he : e ≤ 0 := de ▸ le_sup_right
    rcases hd.eq_or_lt with rfl | hd
    · rw [zero, V.incl_self V.bundle_one]
      simpa using (V.incl (b e) 1).im_le_full
    rcases he.eq_or_lt with rfl | he
    · rw [zero, V.incl_self V.bundle_one]
      simpa using (V.incl (b d) 1).im_le_full
    exact L.bill_cover_neg hg T hd he de (p d) (p e)

end Twist

/-! ## Molds -/

open Budget OAI.NumberTheory.HeckeWeil.AR

variable (R : ∀ i, (W i).Lit (g i))
  {X Y Z T : Mold} {A : X.Mat Y}

omit [Small.{1} ι] [UPTheory] in
lemma adm_mold (hg : Exhaust U g) (hx : X.Good ⊤) : Adm U W (fun i => (R i).obj X) := by
  refine Adm.of_neutral ((hg.mold hx).mono fun i hi => (R i).neutral hi) ?_
  obtain ⟨C, hC⟩ := hx.fits
  have bound : ∀ᶠ D in divFilter, X.id.rate D ≤ C := by
    filter_upwards [hC, divFilter.eventually_pos] with D hD hpos
    unfold Mold.Mat.rate dsq
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (X.id D).rank_le_card_height.trans hD
  refine ⟨C, ?_⟩
  filter_upwards [hg.mold hx] with i hi
  have q := le_of_tendsto ((R i).rank (Mold.Mat.global_id hi)) ((R i).ultra_le bound)
  rw [(R i).map_id hi, Ob.len_id] at q
  exact q

structure MoldLinks where
  obj : Mold → L.BLink
  one : obj 1 = 1
  add (X Y : Mold) : obj (X + Y) = (obj X).plus (obj Y)
  mul (X Y : Mold) : obj (X * Y) = obj X * obj Y
  src {X : Mold} : X.Good ⊤ → (obj X).src = fun i => (R i).obj X
  exhaust : Exhaust U g

omit [V.Core] [L.BundleLaws] in
lemma exists_mold_links (hg : Exhaust U g) : Nonempty (L.MoldLinks R) := by
  let atom (X) := L.raw (fun i => (R i).obj X)
  let a : Mold → L.BLink := Mold.rec 1 (atom .block)
    (fun k n e => atom (.atom k n e)) (fun _ _ => BLink.plus) (fun _ _ => (· * ·))
  have add (X Y) : a (X+Y) = (a X).plus (a Y) := rfl
  have mul (X Y) : a (X*Y) = a X * a Y := rfl
  refine ⟨a, rfl, add, mul, ?_, hg⟩
  intro X hx
  induction X with
  | one => simp [show a 1 = 1 from rfl]; rfl
  | block | atom => exact L.raw_src (adm_mold R hg hx)
  | add _ _ ix iy => simp [add, ix hx.1, iy hx.2.1]
  | mul _ _ ix iy => simp [mul, ix hx.1, iy hx.2]; rfl

namespace MoldLinks

variable {L R} (a : L.MoldLinks R)

def map (A : X.Mat Y) : V.G.Arr :=
  (a.obj X).g.arr (a.obj Y).g (fun i => (R i).map A)

section
omit [∀ i, (W i).Core] [V.Core] [L.BundleLaws]

lemma compat (hx : X.Good ⊤) :
    ∀ᶠ i in U, X.Good (g i) ∧ (W i).η.ob ((R i).obj X) = (a.obj X).g.src i :=
  (a.exhaust.mold hx).and (by simpa only [a.src hx] using (a.obj X).eta_src)

lemma arr (ha : A.Global ⊤) :
    (a.obj X).g.Arr (a.obj Y).g (fun i => (R i).map A) (a.map A) := by
  refine ⟨?_, rfl⟩
  filter_upwards [a.compat ha.src, a.compat ha.tgt] with i hx hy
  rw [← hx.2, ← hy.2]
  exact (R i).map_on A

lemma rank (ha : A.Global ⊤) :
    Tendsto A.rate (U.bind (fun i => (R i).ultra)) (𝓝 (len (a.map A))) := by
  intro s hs
  change ∀ᶠ i in U, A.rate ⁻¹' s ∈ (R i).ultra
  filter_upwards [(a.arr ha).len.eventually (eventually_eventually_nhds.mpr hs),
    a.exhaust.mat ha] with i hi h
  exact (R i).rank h hi

lemma map_eq {A : X.Mat Y} {f : ∀ i, (W i).G.Arr} {b} {x y : L.BLink}
    (hx : a.obj X = x) (hy : a.obj Y = y)
    (p : x.g.Arr y.g f b)
    (h : ∀ᶠ i in U, (R i).map A = f i) :
    a.map A = b := by
  subst x y
  exact (p.congr (h.mono fun _ => Eq.symm)).eq

end

def reading : V.Reading (Mold.Good ⊤) (fun A => A.Global ⊤) where
  obj X := (a.obj X).tgt
  obj_one := by simp [a.one]
  obj_add := by simp [a.add]
  obj_mul := by simp [a.mul]
  neutral h := by
    apply BLink.neutral
    rw [a.src h]
    exact (a.exhaust.mold h).mono fun i => (R i).neutral

  map := a.map
  map_on A := by simp [map, BLink.eta_tgt]
  map_id {X} hx := by
    rw [BLink.eta_tgt]
    refine a.map_eq rfl rfl (.id _) ?_
    filter_upwards [a.compat hx] with i h
    rw [(R i).map_id h.1, h.2]
  map_add ha hb := by
    refine a.map_eq rfl rfl ((a.arr ha).add (a.arr hb)) ?_
    filter_upwards [a.exhaust.mat ha, a.exhaust.mat hb] with i using (R i).map_add
  map_comp hb ha := by
    refine a.map_eq rfl rfl ((a.arr hb).comp (a.arr ha)) ?_
    filter_upwards [a.exhaust.mat hb, a.exhaust.mat ha] with i using (R i).map_comp
  map_ten ha hb := by
    refine a.map_eq (a.mul ..) (a.mul ..) ((a.arr ha).mul (a.arr hb)) ?_
    filter_upwards [a.exhaust.mat ha, a.exhaust.mat hb] with i using (R i).map_ten

  map_fst {X Y} hx hy e := by
    rw [BLink.eta_tgt, BLink.eta_tgt]
    refine a.map_eq (a.add ..) rfl (.fst (a.obj X).g (a.obj Y).g) ?_
    filter_upwards [a.compat hx, a.compat hy] with i h k
    rw [(R i).map_fst h.1 k.1 e, h.2, k.2]
  map_snd {X Y} hx hy e := by
    rw [BLink.eta_tgt, BLink.eta_tgt]
    refine a.map_eq (a.add ..) rfl (.snd (a.obj X).g (a.obj Y).g) ?_
    filter_upwards [a.compat hx, a.compat hy] with i h k
    rw [(R i).map_snd h.1 k.1 e, h.2, k.2]
  map_swap {X Y} hx hy := by
    rw [BLink.eta_tgt, BLink.eta_tgt]
    refine a.map_eq (a.mul ..) (a.mul ..) (.swap (a.obj X).g (a.obj Y).g) ?_
    filter_upwards [a.compat hx, a.compat hy] with i h k
    rw [(R i).map_swap h.1 k.1, h.2, k.2]
  map_lunit {X} hx := by
    rw [BLink.eta_tgt]
    refine a.map_eq (x := a.obj X) (by simp [a.mul, a.one]) rfl (.id _) ?_
    filter_upwards [a.compat hx] with i h
    rw [(R i).map_lunit h.1, h.2]
  map_runit {X} hx := by
    rw [BLink.eta_tgt]
    refine a.map_eq (x := a.obj X) (by simp [a.mul, a.one]) rfl (.id _) ?_
    filter_upwards [a.compat hx] with i h
    rw [(R i).map_runit h.1, h.2]
  map_assoc {X Y Z} hx hy hz := by
    simp only [BLink.eta_tgt]
    let x := a.obj X * a.obj Y * a.obj Z
    refine a.map_eq (x := x) (y := x) (by simp [x, a.mul]) (by simp [x, a.mul, mul_assoc])
      (.id x.g) ?_
    filter_upwards [a.compat hx, a.compat hy, a.compat hz] with i h k m
    rw [(R i).map_assoc h.1 k.1 m.1, h.2, k.2, m.2]
    rfl

  ultra := U.bind (fun i => (R i).ultra)
  ultra_le := by
    intro s h
    change ∀ᶠ i in U, s ∈ (R i).ultra
    exact .of_forall fun i => (R i).ultra_le h
  rank := a.rank

end MoldLinks

/-- Lit limit with compatibility on lines. -/
public theorem exists_lit [L.FractionLaws] [L.PlaceLaws] (hg : Exhaust U g) :
    ∃ r : V.Lit ⊤, ∀ d, L.Pass (fun i => (R i).line d) 1 (r.line d) := by
  obtain ⟨S,p⟩ := L.exists_twist hg (fun i => (R i).toTwist)
  obtain ⟨a⟩ := L.exists_mold_links R hg
  refine ⟨⟨a.reading, S, ?_⟩, p⟩
  intro X Y A d ha _ pay
  have h := ha.global pay
  let b : L.BLink := ⟨_, _, _, p d⟩
  apply (a.obj X).integral (b * a.obj Y) (s := fun i => (R i).map A)
  · rw [BLink.g_mul, show b.g = 1 from rfl, one_mul]
    exact a.arr h
  · rw [BLink.src_mul, a.src ha.src, a.src ha.tgt]
    filter_upwards [hg.mat h, hg.bill d] with i hi hd
    exact (R i).integral hi.toGood hd pay

end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra
