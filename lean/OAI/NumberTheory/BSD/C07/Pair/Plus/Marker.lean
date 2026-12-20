module

public import OAI.NumberTheory.BSD.C07.Pair.Plus.Arrow
public import OAI.NumberTheory.BSD.C04.Packet.Shortening
public import OAI.NumberTheory.BSD.AG.Marks.API
import OAI.NumberTheory.BSD.C04.Wall.Lexact
import OAI.NumberTheory.BSD.C07.Spin.Push
import OAI.NumberTheory.BSD.C07.Pair.Mean.Expansion

/-!
# Marker pencils and tails

* `Marks.Valid.pencil` on basic axial pencils.
* `Marks.Valid.arrow_short`, `Marks.Valid.reflect_arrow`.
* Proof of `MarksVoiceAPI`.
-/

noncomputable section

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07

attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instModuleSubtypeMem

section Sign
variable {C : Stage} {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}

private theorem negate_right (h : f.LExact g) : f.LExact (-g) := by
  refine ⟨h.1,h.2.trans ?_⟩
  ext; simp

private theorem negate_short (h : f.Short g) : f.Short (-g) := by
  refine ⟨h.1,(negate_right h.lexact).2,fun z => ?_⟩
  obtain ⟨y,hy⟩ := h.surjective (-z)
  exact ⟨y,by simp [hy]⟩

private theorem flip_boundary {I : Type} [AddCommGroup I] {W : I → C.Obj}
    (a b : GOp W W) (j k : I) :
    (-b.run j k).desc (a.run j k) = -(a.boundary b j j k) := by
  ext; simp; abel

end Sign

variable {κ : Type} {E G : Geo} {z : Axis} {cv : Color}

private theorem axisInc_sq (i : κ) (q : ℚ) :
    axisInc i (unitWt q) = q • (Col.axis i).sq ℚ := by
  classical
  rw [axisInc_unitWt, Col.sq_eq, Col.vec_axis]
  refine Herm.ext (fun j k => ?_)
  rw [Herm.diag_apply, Herm.smul_apply, smul_eq_mul, Herm.outer_apply, star_trivial]
  by_cases e : j = i
  · subst j
    by_cases f : k = i
    · subst k; simp
    · rw [ite_eq_right (Ne.symm f), Pi.single_eq_of_ne f, mul_zero, mul_zero]
  · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne e, ite_self, zero_mul, mul_zero]

variable [MarkAPI]

private theorem keyBasic [GeoMarkAlg] (hz : z.Fits cv) :
    (keyOut E cv z 2 (markZ E z ^ 2)).Pencil (keyOut E cv z 2 (markX E z)) := by
  refine hz.keyOut_pencil (by decide) ?_ ?_ ?_
  · rw [Axis.w_two]
    exact pow_mem_sections (markZ_mem E true z) 2
  · rw [Axis.w_two]
    exact markX_mem E true z
  · exact (noBase_iff_isCoprime.mp (markZX_noBase E z)).pow_left

section

variable [Finite κ] [RFClosed]
variable {S : ArithSys} {pkt : PacketSys S G κ} {M : Marks pkt E cv}
variable {i : κ} {A B D : Herm κ ℚ}

namespace Marks

omit [MarkAPI] in
@[expose] public def keyOp (M : Marks pkt E cv) (z : Axis) (i : κ) (s : MarkVal) :=
  M i (keyOut E cv z 2 s)

omit [MarkAPI] in
private theorem deg_keyOp (s) :
    (M.keyOp z i s).deg = axisInc i (unitWt 2) := by rw [keyOp, MarkerAct.deg, wt_keyOut]

namespace Valid

variable [GeoMarkAlg] [PacketSys.Shortening]
variable (h : M.Valid) {m : PktMode} {d : ℝ} (hp : pkt.Base m d) (hz : z.Fits cv)
include h hp hz

private theorem op_pair :
    pkt.PencilShort (M.keyOp z i (markZ E z ^ 2)) (M.keyOp z i (markX E z)) := by
  refine hp.short.pencil (h.mark i) (keyBasic hz) ?_ (show (0:ℚ) < 2 by decide) (m.ray_axis i)
  rw [wt_keyOut, axisInc_sq]

/-- Basic marker pencils. -/
public theorem pencil
    (e : B - A = axisInc i (unitWt 2)) (e' : D - B = axisInc i (unitWt 2)) :
    let x := M.keyOp z i (markZ E z ^ 2)
    let y := M.keyOp z i (markX E z)
    let f := (x.run A B).prod (y.run A B)
    let g := (-y.run B D).desc (x.run B D)
    f.LExact g ∧ (A.PD → f.Short g) := by
  dsimp only
  rw [flip_boundary]
  have u (s) : A + (M.keyOp z i s).deg = B := by rw [deg_keyOp, ← e, add_sub_cancel]
  have v (s) : B + (M.keyOp z i s).deg = D := by rw [deg_keyOp, ← e', add_sub_cancel]
  have l := (h.op_pair (i:=i) hp hz).lex
  refine ⟨negate_right (l.lexact (u _) (u _) (v _)), fun ha =>
    negate_short ((l.short_iff (u _) (u _) (v _)).mpr ?_)⟩
  apply (h.mark i).cover (keyBasic hz)
  rw [wt_keyOut, wt_keyOut, ← e', sub_sub_cancel, e', ← e, sub_sub_cancel]
  exact ha

variable {a b c : κ → ℚ}

omit h hp hz [PacketSys.Shortening] [MarkAPI] [GeoMarkAlg] in
private theorem arrow_two (g : b i - a i = 2) (s) :
    M.arrow z i a b s = (M.keyOp z i s).run _ _ := by rw [arrow,g]; rfl

public theorem arrow_short (e : AxisStep i a b) (e' : AxisStep i b c)
    (g : b i - a i = 2) (g' : c i - b i = 2) (ha : (Herm.diag a).PD) :
    let s := markZ E z ^ 2
    let t := markX E z
    ((M.arrow z i a b s).prod (M.arrow z i a b t)).Short
      ((-M.arrow z i b c t).desc (M.arrow z i b c s)) := by
  intro s t
  rw [arrow_two g, arrow_two g, arrow_two g', arrow_two g']
  exact (h.pencil hp hz (by rw [e.diag_sub,g]) (by rw [e'.diag_sub,g'])).2 ha

public theorem reflect_arrow (e : AxisStep i a b) (g : b i - a i = 2)
    {P : S.A.Point} (hP : P.Good (S.goodEnv G).place)
    (B : Box) (w : ℝ) (v : Col κ) (label : Dyad) (depth : ℝ) :
    let y := P.dspec _ (pkt.Y (Herm.diag b) B w v label depth)
    (P.map ((M.arrow z i a b (markZ E z ^ 2)).rf.slot B w)).dmap y ⊔
      (P.map ((M.arrow z i a b (markX E z)).rf.slot B w)).dmap y =
      P.dspec _ (pkt.Y (Herm.diag a) B w v label depth) := by
  rw [arrow_two g, arrow_two g]
  refine (h.op_pair hp hz).point hP ?_ _ _ _ _ _
  rw [deg_keyOp, ← g, ← e.diag_sub, add_sub_cancel]

private theorem voice_proof {f} (hf : LineFit i f) :
    (M.voice z i f).Valid E (S.kRF G) z (Set.Ioi 0) where
  div := hz.div
  nonempty := Set.nonempty_Ioi
  upper := isUpperSet_Ioi _
  one _ := M.arrow_one hz _ _
  add _ _ hs ht := M.arrow_add hz (by rwa [hf.live,hf.live]) (by rwa [hf.live,hf.live])
  smul _ _ r hs := h.arrow_smul hz r (by rwa [hf.live,hf.live])
  mul _ _ _ ht hs := M.arrow_mul hz (hf.step _ _)
    (by rwa [hf.live,hf.live]) (by rwa [hf.live,hf.live])
  basic ha := h.arrow_short hp hz (hf.step _ _) (hf.step _ _)
    (by rw [hf.live,hf.live,add_sub_cancel_left])
    (by rw [hf.live,hf.live,add_sub_cancel_left]) (hf.pd_iff.mpr ha)

end Valid
end Marks
end

namespace Voice

omit [MarkAPI]
variable {C : Stage} [C.Strict]

private theorem short_of_vol {X Y Z : C.Obj} {f : X ⟶ₒ Y} {g : Y ⟶ₒ Z}
    (hv : Y.vol = X.vol + Z.vol) (h : f.LExact g) : f.Short g := by
  refine ⟨h.1,h.2,Hom.range_eq_top.mp (eq_of_len_eq le_top ?_)⟩
  have r := g.rank ⊤
  rw [Hom.map_top, top_inf_eq, ← h.2, ← Hom.map_top f, Hom.len_map_of_injective h.1] at r
  exact add_right_cancel (r.trans (hv.trans (add_comm _ _)))

variable {X : ℚ → C.Obj} {v : Voice X} {K : C.Scalars Kalg} {p : Set ℚ}
variable {U : ∀ t, (X t).Cut}
variable (hu : ∀ a b s, (v.op a b s).map (U a) ≤ U b)

omit [C.Strict] in
private def restricted : Voice (fun d => (U d).sub) where
  op a b s := (v.op a b s).subMap _ _ (hu a b s)

private theorem pencil_rest {a b c : ℚ} {s t : MarkVal}
    (h : v.Pencil s t a b c)
    (r : (v.op a b s).comap (U b) ⊓ (v.op a b t).comap (U b) = U a)
    (l : len (U b) + len (U b) = len (U a) + len (U c)) :
    (restricted hu).Pencil s t a b c := by
  refine short_of_vol (by rwa [vol_prod,Cut.vol_sub,Cut.vol_sub,Cut.vol_sub])
    ⟨?_,Hom.exact_iff.mpr ?_⟩
  · intro x y e
    exact (U a).incl_injective (h.1 (congrArg
      (fun p : (U b).sub ×ₒ (U b).sub => ((U b).incl p.1, (U b).incl p.2)) e))
  · intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact (U c).incl_injective (h.2.1.apply_eq_zero ((U a).incl x))
    · intro e
      obtain ⟨x,f⟩ := (Hom.exact_iff.mp h.2.1 ((U b).incl y.1,(U b).incl y.2)).mpr
        (congrArg (U c).incl e)
      obtain ⟨f₁,f₂⟩ := Prod.ext_iff.mp f
      have hx : x ∈ U a := by
        rw [← r]
        let sig : (X b ×ₒ X b) → Prop := fun t => t.1 ∈ U b ∧ t.2 ∈ U b
        exact (congrArg sig f).mpr ⟨(U b).incl_mem _, (U b).incl_mem _⟩
      exact ⟨⟨x,hx⟩,Prod.ext ((U b).incl_injective f₁) ((U b).incl_injective f₂)⟩

include hu in
private theorem tail (h : v.Valid E K z p)
    (r : ∀ a, (v.op a (a+2) (markZ E z ^ 2)).comap (U (a+2)) ⊓
              (v.op a (a+2) (markX E z)).comap (U (a+2)) = U a)
    {q : Set ℚ} (sub : q ⊆ p) (ne : q.Nonempty) (up : IsUpperSet q)
    (l : ∃ r d : ℝ, ∀ t ∈ q, len (U t) = r * (t : ℝ) + d)
    (off : ∀ t ∈ p, t ∉ q → len (U t) = 0) :
    v.HasTail E K z p U :=
  ⟨q, sub, fun t ht hn => (eq_of_len_eq bot_le
      (Cut.len_bot.trans (off t ht hn).symm)).symm,
    restricted hu, {
    div := h.div
    nonempty := ne
    upper := up
    one {a} ha := Hom.ext fun x => (U a).incl_injective
      (DFunLike.congr_fun (h.one (sub ha)) ((U a).incl x))
    add {a b _ _} ha hb hs ht := Hom.ext fun x => (U b).incl_injective
      (DFunLike.congr_fun (h.add (sub ha) (sub hb) hs ht) ((U a).incl x))
    smul {a b s} ha hb r hs := Hom.ext fun x => (U b).incl_injective
      ((DFunLike.congr_fun (h.smul (sub ha) (sub hb) r hs) ((U a).incl x)).trans
       (K.comm_apply (U b).incl r ((restricted hu).op a b s x)).symm)
    mul {a b c _ _} ha hb hc ht hs := Hom.ext fun x => (U c).incl_injective
      (DFunLike.congr_fun (h.mul (sub ha) (sub hb) (sub hc) ht hs) ((U a).incl x))
    basic {a} ha := by
      refine pencil_rest hu (h.basic (sub ha)) (r _) ?_
      obtain ⟨r',d,L⟩ := l
      have hb : a+2 ∈ q := up (le_add_of_nonneg_right zero_le_two) ha
      have hc : a+2+2 ∈ q := up (le_add_of_nonneg_right zero_le_two) hb
      rw [L _ hb,L _ ha,L _ hc]
      push_cast
      ring
  }, fun _ _ _ _ _ _ => rfl⟩

end Voice

open OrderDual
open scoped HeckeWeil.AR.DualLen

variable [Finite κ] [RFClosed]
variable {S : ArithSys} {pkt : PacketSys S G κ} {M : Marks pkt E cv}
variable {i : κ} {f : ℚ → κ → ℚ} {d : ℝ}

section

omit [MarkAPI]

omit [RFClosed] [Finite κ] in
private theorem ramp (u t a : ℝ) (ht : 0 < t) :
    u*t - u*t*min 1 (a/t) = u * max 0 (t-a) := by
  rcases le_total a t with hat|hta
  · rw [min_eq_right (div_le_one_of_le₀ hat ht.le), max_eq_right (sub_nonneg.mpr hat),
        mul_assoc u t, mul_div_cancel₀ _ ht.ne', mul_sub]
  · rw [min_eq_left ((one_le_div ht).mpr hta), max_eq_left (sub_nonpos.mpr hta),
        mul_one, sub_self, mul_zero]

private theorem rank_slope (hp : pkt.Base .axial d) (hf : LineFit i f) (B w) :
    ∃ u : ℝ, ∀ t : ℚ, 0 < t →
      (pkt.slot (Herm.diag (f t)) B w).rank = u * t := by
  classical
  let := Fintype.ofFinite κ
  let s := Finset.univ.erase i
  refine ⟨d * ↑(∏ j ∈ s, f 0 j) * B.m, fun t ht => ?_⟩
  have hd := PktMode.axial.pd (Herm.isDiag_diag _) (hf.pd_iff.mpr ht)
  have e : (∏ j ∈ s, f t j) = ∏ j ∈ s, f 0 j :=
    Finset.prod_congr rfl fun j hj => hf.step t 0 j (Finset.mem_erase.mp hj).1
  rw [hp.rank, hd.delta, Herm.det_diag, ← Finset.univ.mul_prod_erase _ (Finset.mem_univ i),
    hf.live,e,Rat.cast_mul]
  ring

private theorem packet_ramp (hp : pkt.Base .axial d) (hf : LineFit i f)
    (B w v g e) :
    ∃ r a : ℝ, ∀ t : ℚ, 0 < t →
      len (ofDual (pkt.Y (Herm.diag (f t)) B w v g e)) =
        r * max 0 ((t:ℝ)-a) := by
  obtain ⟨u,rank⟩ := rank_slope hp hf B w
  by_cases hv : PktMode.axial.Column v
  swap
  · refine ⟨u,0,fun t ht => ?_⟩
    have ht' : (0:ℝ) < ↑t := by exact_mod_cast ht
    rw [hp.off hv, sub_zero, max_eq_right ht'.le]
    exact rank t ht
  obtain ⟨j,rfl⟩ := hv
  have formula (t : ℚ) (ht : 0 < t) :
      len (ofDual (pkt.Y (Herm.diag (f t)) B w j.col g e)) =
        u*t - u*t*min 1 (max e 0 / (f t j.idx : ℝ)) := by
    have det := (hf.pd_iff.mpr ht).det_pos
    rw [← rank t ht, ← Herm.diag_diag (f t) j.idx,
      ← (Herm.isDiag_diag (f t)).span_signed det.ne',
      ← hp.len_Y (PktMode.axial.column_signed j) _ B w g, DCut.len_def]
    exact (sub_sub_cancel _ _).symm
  by_cases h : j.idx = i
  · refine ⟨u,max e 0,fun t ht => ?_⟩
    rw [formula t ht,h,hf.live,ramp _ _ _ (by exact_mod_cast ht)]
  · refine ⟨u - u * min 1 (max e 0 / (f 0 j.idx : ℝ)),0,fun t ht => ?_⟩
    have ht' : (0:ℝ) < ↑t := by exact_mod_cast ht
    rw [formula t ht,hf.step t 0 j.idx h, sub_zero, max_eq_right ht'.le, sub_mul,
        mul_right_comm u (t:ℝ)]

end

variable [GeoMarkAlg] [PacketSys.Shortening]

private theorem packet_tail (h : M.Valid) (hp : pkt.Base .axial d) (hz : z.Fits cv)
    (hf : LineFit i f) (B w v g e) :
    ((M.voice z i f).push (rfG _ (.slot B w))).HasTail E S.k.G.toScalars z (Set.Ioi 0)
      (fun t => ofDual (pkt.Y (Herm.diag (f t)) B w v g e)) := by
  obtain ⟨r,a,L⟩ := packet_ramp hp hf B w v g e
  refine Voice.tail ?_ ((h.voice_proof hp hz hf).push (S.k.linear_rfG _ _)) ?_
    (q := {t : ℚ | 0 < t ∧ a ≤ t}) (fun _ ht => ht.1) ?_ ?_ ⟨r,-(r*a),?_⟩ ?_
  · exact fun _ _ _ => h.respects_arrow _ _ _ _ _ B w v g e
  · intro t
    exact h.reflect_arrow hp hz (hf.step _ _) (by rw [hf.live,hf.live,add_sub_cancel_left])
      (S.A.genPoint_good _) B w v g e
  · obtain ⟨t,ht⟩ := exists_rat_gt (max 0 a)
    obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
    exact ⟨t,by exact_mod_cast ht₁,ht₂.le⟩
  · exact fun _ _ h' ht => ⟨lt_of_lt_of_le ht.1 h', ht.2.trans (by exact_mod_cast h')⟩
  · intro t ht
    rw [L t ht.1, max_eq_right (sub_nonneg.mpr ht.2), mul_sub, sub_eq_add_neg]
  · intro t ht hn
    have lt : ↑t < a := lt_of_not_ge fun he => hn ⟨ht,he⟩
    rw [L t ht, max_eq_left (sub_nonpos.mpr lt.le), mul_zero]

public theorem fillMarksVoiceAPI : MarksVoiceAPI where
  valid_voice h _ _ hp _ hz _ _ hf := h.voice_proof hp hz hf
  packet_voice h _ hp _ hz _ _ hf := packet_tail h hp hz hf

end OAI.NumberTheory.BSD.C07
