module
public import OAI.Geometry.PlaneColoring.Band.Air.Definitions
import OAI.Geometry.PlaneColoring.Book.View.PaletteReadings

/-!
# Geometric supports and projections for Air

Read jets on linked corners of a match (`project_jet`). Use atlas coverage
to get square support:
* at a sight, on active directions forced by visibility (`sight_square`);
* pressing a jet with two marks, if the answering bow is active (`jet_press`).

For square support we find a match with the desired point and directions,
then use view deltas to take account of the chosen frames, and normalize
port data for the square.
-/

namespace OAI.Geometry.PlaneColoring.Band.Air
open Book Pipes

variable {H : Cover} {s : Score H} {d : Tree}

/-- Atlas coverage in an axis-symmetric form. -/
private lemma find_square (A : Atlas) [A.Good s] (v : View s) (P : Ang → Ang → Prop)
    (swap : ∀ a b, P a b → P b a) (h : ∃ a b, P a b) :
    ∃ (z : SqId) (r : Place) (_M : Match s r (A.square z)) (u : Ix),
      z.ult A.ns ∧ ((A.square z).corner u).reached ∧
      r.pos u = v.x ∧ P (r.dir u false) (r.dir u true) := by
  obtain ⟨a,b,h⟩ := h
  have cov : Coverage s A.Selected := Atlas.Good.coverage
  obtain ⟨_, ⟨z,hz,rfl⟩, r,u,j,M,hu,hx,rfl,rfl⟩ := cov _ v.node a b
  refine ⟨z,r,M,u,hz,hu,hx,?_⟩
  cases j
  · exact h
  · exact swap _ _ h

private lemma bow_read (v : View s) (x : ℂ) (a b : Ang) :
    ordered (bow (v.pair a b)) ∧
    ∃ c d, v.pair c d = bow (v.pair a b) ∧ tip x c d = tip x a b := by
  refine ⟨ordered_bow _ (v.valid_gap a b), ?_⟩
  rcases bow_spec (v.pair a b) with h | h
  · exact ⟨a,b,h.symm,rfl⟩
  · exact ⟨b,a,(v.pair_swap b a).trans h.symm,tip_swap ..⟩

private lemma node_pair [d.Good] {p : PreferredFrames d s} {i : Ctx} {v : View s} (hv : p.fits v i)
    {a b : Ang} {x : Pair} (h : v.pair a b = x) : p.node.Pair i x.p x.d x.q := by
  subst x
  exact PreferredFrames.node_pair.mpr ⟨v,a,b,hv,rfl,rfl,rfl⟩

private lemma ne_opp (u : Ix) : u ≠ opp u := by
  revert u; decide

private lemma pos_opp (r : Place) (u : Ix) :
    r.pos (opp u) = r.pos u + dir (r.dir u false) + dir (r.dir u true) := by
  have h := r.dir_parallel u false
  simp only [Bool.not_false] at h
  rw [opp, Place.pos_other, Place.pos_other, h]

private lemma dir_opp (r : Place) (u : Ix) (j : Bool) :
    r.dir (opp u) j = r.dir u j + 3 := by
  cases j
  · exact (r.dir_parallel _ true).trans (r.dir_other _ false)
  · rw [opp, Place.dir_other]
    exact congrArg (· + 3) (r.dir_parallel _ false)

section Match
variable {r : Place} {z : Square}
variable (M : Match s r z) {u t : Ix} (hu : (z.corner u).reached)
include M hu

private lemma active [Census s] (j : Bool) :
    ((z.corner u).pipe j).on ↔ s.active (r.pos u) (r.dir u j) := by
  rw [← M.pipe u hu j, View.pipe_on, Match.x]

variable [Sound]

private lemma gap_zero :
    z.gap u = 0 ↔ r.dir u true = r.dir u false := by
  rw [← M.gap_view u hu, View.gap_eq_zero]

private lemma pos_target :
    r.pos (target z u) = tip (r.pos u) (r.dir u false) (r.dir u true) := by
  rw [target]
  by_cases h : z.gap u = 0
  · rw [ite_eq_left (beq_iff_eq.mpr h), (gap_zero M hu).mp h, tip_self, side, Place.pos_other]
  · rw [ite_eq_right (mt beq_iff_eq.mp h), pos_opp, tip_ne]
    exact Ne.symm (mt (gap_zero M hu).mpr h)

private lemma across_delta (ht : (z.corner t).reached) :
    across z u t = (M.view u hu).delta (M.view t ht) := by
  apply Sound.frame_inj (Sound.valid_comp ..) (View.valid_delta ..)
  simp [View.frame_delta, Match.f, mul_assoc]

private lemma far_delta (ht : (z.corner t).reached) (v w : View s)
    (q : Port) (hw : (M.view t ht).delta w = q.g) :
    v.delta w = (far z u t ((M.view u hu).delta v) q).g := by
  apply Sound.frame_inj (View.valid_delta ..) (Sound.valid_comp ..)
  simp [← hw, across_delta M hu ht, View.frame_delta, mul_assoc]

private lemma farFrame_delta (ht : (z.corner t).reached) (v w : View s) :
    farFrame z u t ((M.view u hu).delta v) (v.delta w) = (M.view t ht).delta w := by
  apply Sound.frame_inj (Sound.valid_comp ..) (View.valid_delta ..)
  simp [across_delta M hu ht, View.frame_delta, mul_assoc]

variable [Census s]

private lemma here_delta (v : View s) (hx : r.pos u = v.x) :
    here z u ((M.view u hu).delta v) = bow (v.pair (r.dir u false) (r.dir u true)) := by
  rw [here, ← M.pair u hu, View.pair_delta _ _ ((M.x u hu).trans hx)]

private lemma crowned_iff :
    crowned z u ↔ H.Crown (r.pos u) := by
  rw [crowned, Bool.and_eq_true, ← M.ty u hu, View.crown, Match.x]
  exact and_iff_right hu

private lemma crown_view (hc : crowned z u) (v : View s) (hx : r.pos u = v.x) :
    v.ty.crown := by
  rw [View.crown, ← hx]
  exact (crowned_iff M hu).mp hc

private lemma eligible_of (hc : H.Crown (r.pos u))
    (ha : s.active (r.pos u) (r.dir u false)) (hb : s.active (r.pos u) (r.dir u true)) :
    eligible z u := by
  rw [eligible, Bool.and_eq_true, Bool.and_eq_true, crowned_iff M hu]
  exact ⟨⟨hc, (active M hu false).mpr ha⟩, (active M hu true).mpr hb⟩

end Match

variable [Sound] [Census s] [d.Good]

/-! ## Linking two corners gives a jet -/

private lemma cast_read {r : Place} {z : Square} (M : Match s r z)
    {u t : Ix} (hu : (z.corner u).reached)
    (h : t = side u ∨ (t = opp u ∧ z.gap u ≠ 0)) (v : View s) (hx : r.pos u = v.x) :
    let x := castBow z u t ((M.view u hu).delta v)
    ordered x ∧ ∃ a b, v.pair a b = x ∧ r.pos t = tip v.x a b := by
  dsimp only
  rw [castBow]
  split
  · rename_i hs
    obtain rfl := beq_iff_eq.mp hs
    constructor
    · simp [ordered]
      rw [← Bool.not_eq_true, BitVec.ult_iff_toNat_lt]
      exact lt_irrefl _
    refine ⟨r.dir u false, r.dir u false, ?_, ?_⟩
    · rw [View.pair, View.gap_self,
        ← View.pipe_delta _ _ ((M.x u hu).trans hx), Match.pipe]
      rfl
    · rw [side, Place.pos_other, tip_self, hx]
  · rename_i hs
    obtain ⟨rfl,hg⟩ := h.resolve_left (mt beq_iff_eq.mpr hs)
    have ht : opp u = target z u := (ite_eq_right (mt beq_iff_eq.mp hg)).symm
    rw [here_delta M hu v hx, ht, pos_target M hu, hx]
    obtain ⟨ho,a,b,he,ht⟩ := bow_read v v.x (r.dir u false) (r.dir u true)
    exact ⟨ho,a,b,he,ht.symm⟩

omit [Census s] in
private lemma rotate_docks {p : PreferredFrames d s} {v : View s} {q : Port}
    (hq : p.docks v q) {k} (hk : d.K q.i k) :
    p.docks v (rotate k q) := by
  obtain ⟨w,hx,hw,he⟩ := hq
  refine ⟨_, ?_, hw.turn hk, ?_⟩
  · exact hx
  · apply Sound.frame_inj (View.valid_delta ..) (Sound.valid_comp ..)
    simp [← he, View.frame_delta, mul_assoc]

variable (A : Atlas) (p : PreferredFrames d s) (c : CanonicalCosets) in
/-- Project jets at squares. -/
public theorem project_jet (e z u q v r k l) :
    Square.Two A p c e z u q v r →
      linked (A.square z) u v → d.K q.i k → d.K r.i l →
      Jet p q.i (castBow (A.square z) u v (rotate k q).g)
        (far (A.square z) u v (rotate k q).g (rotate l r)) := by
  rintro ⟨R, M, -, ⟨hu,hq,-⟩, ⟨hv,hr,-⟩, -⟩ h hk hl
  simp only [linked, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨w, hw, hfw, hew⟩ := rotate_docks hq hk
  obtain ⟨w', hw', hfw', hew'⟩ := rotate_docks hr hl
  rw [M.x u hu] at hw
  rw [M.x v hv] at hw'
  rw [← hew]
  obtain ⟨ho,a,b,he,ht⟩ := cast_read M hu h.2 w hw
  exact ⟨ho,w,a,b,w',hfw,crown_view M hu h.1.1 _ hw,he,hw'.symm.trans ht,hfw',
    crown_view M hv h.1.2 _ hw', far_delta M hu hv _ _ _ hew'⟩

variable {A : Atlas} {p : PreferredFrames d s}

/-- A realized corner supplies `Post` support in the frame of any
fitting view there. Canonicalize the resulting port to communicate
this realization to the square constraints. -/
private lemma post (c : CanonicalCosets) [CanonicalCosets.Good d c] {r : Place} {z : SqId}
    (M : Match s r (A.square z)) (hz : z.ult A.ns)
    {u : Ix} (hu : ((A.square z).corner u).reached) (hel : eligible (A.square z) u)
    {i e} {v : View s} (hx : r.pos u = v.x) (hv : p.fits v i) (hi : d.front e i) :
    Post A p c e i z u ((M.view u hu).delta v) ∧
      Square.Touch A p c e M u (canon d c ⟨i,(M.view u hu).delta v⟩) := by
  let g := (M.view u hu).delta v
  have hd : p.docks (M.view u hu) ⟨i,g⟩ := ⟨v,(M.x u hu).trans hx,hv,rfl⟩
  have ht : Square.Touch A p c e M u (canon d c ⟨i,g⟩) :=
    ⟨hu, hd.normalized c, hi, hd.idem c⟩
  have he : d.ty i = (M.view u hu).ty := hd.ty
  refine ⟨⟨hel, he.trans (M.ty ..), ?_, ?_, r,M,hz,ht⟩, ht⟩
  · rw [he]
    exact hd.stab
  · rw [here_delta M hu v hx]
    obtain ⟨-,_,_,he,-⟩ := bow_read v v.x (r.dir u false) (r.dir u true)
    exact node_pair hv he

/-! ## Visibility gives square support -/

private def bridge (s : Score H) (x y : ℂ) (a b : Ang) : Prop :=
  y = x + dir a + dir b ∧ a ≠ b ∧ a + 3 ≠ b ∧
    s.active x a ∧ s.active x b ∧ s.active y (a+3) ∧ s.active y (b+3)

omit [Sound] [Census s] in
private lemma bridge_swap {x y : ℂ} (a b) :
    bridge s x y a b → bridge s x y b a := by
  rintro ⟨h,hn,ho,ha,hb,ha',hb'⟩
  exact ⟨h.trans (add_right_comm ..), hn.symm,
    fun h => ho (by rw [← h, add_three_add_three]), hb,ha,hb',ha'⟩

omit [Sound] in
/-- From reaching one bridge endpoint, also reach the opposite.
Cross the first side by activity at the start; cross the second
side by activity at the end. -/
private lemma bridge_reach {r : Place} {z : Square} (M : Match s r z)
    {u : Ix} (hu : (z.corner u).reached)
    (ha : s.active (r.pos u) (r.dir u false))
    (hb : s.active (r.pos (opp u)) (r.dir (opp u) true)) :
    (z.corner (opp u)).reached := by
  have hs := M.reach hu ((active M hu false).mpr ha)
  rw [opp, Place.pos_other, Place.dir_other, Score.active_opposite] at hb
  exact M.reach hs ((active M hs true).mpr hb)

private lemma bridge_support {r : Place} {z : Square} (M : Match s r z)
    {u : Ix} (hu : (z.corner u).reached) {y : ℂ}
    (hb : bridge s (r.pos u) y (r.dir u false) (r.dir u true))
    (hf : H.Facing (r.pos u) y) :
    r.pos (opp u) = y ∧ (z.corner (opp u)).reached ∧
      eligible z u ∧ eligible z (opp u) ∧ face z u ∧
      span (r.pos u) y = radius (z.gap u) := by
  obtain ⟨hy, hn, ho, ha, hb, ha', hb'⟩ := hb
  obtain rfl : r.pos (opp u) = y := (pos_opp ..).trans hy.symm
  rw [← dir_opp] at ha' hb'
  have ht := bridge_reach M hu ha hb'
  have het := eligible_of M ht hf.right ha' hb'
  refine ⟨rfl, ht, eligible_of M hu hf.left ha hb, het, ?_, ?_⟩
  · simp only [face, Bool.and_eq_true, bne_iff_ne]
    rw [← M.gap_view u hu, ← M.ty u hu, ← M.ty _ ht, across_delta M hu ht]
    rw [← M.x u hu, ← M.x _ ht] at hf
    rw [faces_iff _ _ ((View.crown _).mpr hf.left) ((View.crown _).mpr hf.right)]
    exact ⟨⟨⟨mt (View.gap_eq_zero ..).mp hn.symm,
      mt (View.gap_eq_six ..).mp ho.symm⟩, het⟩, hf⟩
  · rw [hy, ← tip_ne _ hn, ← M.gap_view u hu]
    exact span_tip ..

variable (A) [A.Good s] (c : CanonicalCosets) [CanonicalCosets.Good d c]

variable (p) [H.Good] [H.HasParity] in
/-- Every sight has support on a Face square. -/
public theorem sight_square (e i q k) :
    Sight p e i q k →
    ∃ z u g,
      Post A p c e i z u g ∧
      face (A.square z) u ∧ k = radius ((A.square z).gap u) ∧
      Post A p c e q.i z (opp u)
        (farFrame (A.square z) u (opp u) g q.g) ∧
      Square.Two A p c e z u (canon d c ⟨i,g⟩) (opp u)
        (canon d c ⟨q.i, farFrame (A.square z) u (opp u) g q.g⟩) := by
  rintro ⟨hi,hq,hk,v,w,hv,hw,he,hf,rfl⟩
  obtain ⟨z,r,M,u,hz,hu,hx,hb⟩ := find_square A v (bridge s v.x w.x)
    bridge_swap (hf.visibility ((span_ne ..).mp hk) s)
  rw [← hx] at hb hf
  obtain ⟨hy, ht, hel, het, hface, hs⟩ := bridge_support M hu hb hf
  obtain ⟨hp, hp'⟩ := post c M hz hu hel hx hv hi
  obtain ⟨hq, hq'⟩ := post c M hz ht het hy hw hq
  refine ⟨z,u,_,hp,hface,hx ▸ hs,?_⟩
  rw [← he, farFrame_delta M hu ht]
  exact ⟨hq,r,M,hz,hp',hq',fun h => (ne_opp u h).elim⟩

/-! ## Answering a jet challenge -/

omit [Sound] [Census s] in
private lemma draw {v : View s} {i : Ctx} (hv : p.fits v i)
    {m n} (hm : d.mark i m) (hn : d.mark i n) :
    ∃ a b, Draw p i m n (v.pair a b) := by
  obtain ⟨a, -, ha, -⟩ := hv.mark hm
  obtain ⟨b,hb,hab⟩ : ∃ b, d.hit n (v.pipe b) ∧ (m = n → a = b) := by
    by_cases h : m = n
    · subst n; exact ⟨a, ha, fun _ => rfl⟩
    · obtain ⟨b, -, hb, -⟩ := hv.mark hn
      exact ⟨b, hb, fun h' => (h h').elim⟩
  have ho := ordered_bow (v.pair a b) (v.valid_gap ..)
  rcases bow_spec (v.pair a b) with h | h
  · rw [h] at ho
    exact ⟨a,b,node_pair hv rfl,ho,
      fun he => (v.gap_eq_zero ..).mpr (hab he).symm, .inl ⟨ha,hb⟩⟩
  · rw [h, ← v.pair_swap] at ho
    exact ⟨b,a,node_pair hv rfl,ho,
      fun he => (v.gap_eq_zero ..).mpr (hab he), .inr ⟨hb,ha⟩⟩

omit [Sound] in
private lemma spot_target {z : Square} {u : Ix} (h : spot z u) :
    crowned z (target z u) ∧ u ≠ target z u := by
  by_cases hg : z.gap u = 0
  · rw [target, ite_eq_left (beq_iff_eq.mpr hg)]
    rw [spot, ite_eq_left (beq_iff_eq.mpr hg)] at h
    exact ⟨h, (by decide : ∀ u, u ≠ side u) u⟩
  · rw [target, ite_eq_right (mt beq_iff_eq.mp hg)]
    rw [spot, ite_eq_right (mt beq_iff_eq.mp hg)] at h
    simp only [face, eligible, Bool.and_eq_true] at h
    exact ⟨h.1.2.1.1, ne_opp _⟩

/-- Realize the active answer on a square (`Flight`). If it goes
to a spot, take data at the tip from the same realization. -/
private lemma flight {i e} {v : View s} (hv : p.fits v i) (hi : d.front e i)
    (hc : v.ty.crown) (a b : Ang) (ho : ordered (v.pair a b))
    (ha : (v.pipe a).on) (hb : (v.pipe b).on) :
    ∃ away q, Flight A p c e i (v.pair a b) away q ∧
      (away = true → d.front e q.i ∧
        ∃ w, p.fits w q.i ∧ w.ty.crown ∧ w.x = tip v.x a b ∧ v.delta w = q.g) := by
  obtain ⟨z,r,M,u,hz,hu,hx,ha',hb',hbow,htip⟩ := find_square A v
    (fun a' b' => s.active v.x a' ∧ s.active v.x b' ∧
      v.pair a b = bow (v.pair a' b') ∧ tip v.x a' b' = tip v.x a b)
    (by
      rintro a' b' ⟨ha',hb',he,ht⟩
      refine ⟨hb',ha',?_,(tip_swap ..).trans ht⟩
      rw [v.pair_swap b' a', bow_swap _ (v.valid_gap a' b'), ← he])
    ⟨a,b,(v.pipe_on a).mp ha,(v.pipe_on b).mp hb,(ite_eq_left ho).symm,rfl⟩
  rw [← here_delta M hu v hx] at hbow
  have hel := eligible_of M hu (hx.symm ▸ v.crown.mp hc)
    (hx.symm ▸ ha') (hx.symm ▸ hb')
  obtain ⟨hp, htu⟩ := post c M hz hu hel hx hv hi
  refine ⟨spot (A.square z) u, ?_⟩
  by_cases h : spot (A.square z) u
  · obtain ⟨hc',hne⟩ := spot_target h
    obtain ⟨q, hq⟩ := Square.exists_touch A p c e M _
      (Bool.and_eq_true_iff.mp hc').1
    refine ⟨_, ⟨z,u,_,q,hp,hbow,rfl,fun _ =>
      ⟨rfl,r,M,hz,htu,hq,fun ht => (hne ht).elim⟩⟩, fun _ => ?_⟩
    obtain ⟨ht,⟨w,hw,hfw,hew⟩,hf,-⟩ := hq
    rw [M.x _ ht] at hw
    refine ⟨hf,w,hfw,crown_view M ht hc' w hw, ?_, far_delta M hu ht _ _ _ hew⟩
    rw [← hw, pos_target M hu, hx, htip]
  · exact ⟨default, ⟨z,u,_,default,hp,hbow,rfl,fun ht => (h ht).elim⟩,
      fun ht => (h ht).elim⟩

variable (p) in
/-- Challenge with any two marks. There is an answering bow,
with square support when active, angle compatibility and, under
a facing condition between the two tips, a sight. -/
public theorem jet_press (i x q e m n) :
    Jet p i x q →
    ∃ y k away r, d.front e i → d.front e q.i → d.mark i m → d.mark i n →
      Draw p i m n y ∧ Breeze p i x y k ∧
      (y.p.on → y.q.on →
        Flight A p c e i y away r ∧
        (away = true → k ≠ 3 →
          faces (d.ty q.i) (d.ty r.i) (relate q r).g →
          Sight p e q.i (relate q r) k)) := by
  rintro ⟨ho,v,a,b,w,hv,hc,rfl,hw,hfw,hcw,hew⟩
  by_cases h : d.front e i ∧ d.front e q.i ∧ d.mark i m ∧ d.mark i n
  case neg =>
    exact ⟨v.pair a b, 0, false, q, fun hi hq hm hn => (h ⟨hi,hq,hm,hn⟩).elim⟩
  obtain ⟨hi,hq,hm,hn⟩ := h
  obtain ⟨a',b',hd⟩ := draw hv hm hn
  let k := span (tip v.x a b) (tip v.x a' b')
  have hb : Breeze p i (v.pair a b) (v.pair a' b') k :=
    ⟨ho,hd.2.1,v,a,b,a',b',hv,rfl,rfl,rfl⟩
  refine ⟨v.pair a' b', k, ?_⟩
  by_cases h : (v.pipe a').on ∧ (v.pipe b').on
  case neg =>
    exact ⟨false, q, fun _ _ _ _ => ⟨hd,hb,fun ha hb => (h ⟨ha,hb⟩).elim⟩⟩
  obtain ⟨away,r,hf,ht⟩ := flight A c hv hi hc a' b' hd.2.1 h.1 h.2
  refine ⟨away,r,fun _ _ _ _ => ⟨hd,hb,fun _ _ => ⟨hf, ?_⟩⟩⟩
  intro haway hk hfaces
  obtain ⟨hr,w',hfw',hcw',hw',hew'⟩ := ht haway
  have he : w.delta w' = (relate q r).g :=
    Sound.frame_inj (View.valid_delta ..) (Sound.valid_comp ..)
      (by simp [relate, Port.compose, ← hew, ← hew', View.frame_delta, mul_assoc])
  rw [hfw.ty, hfw'.ty, ← he, faces_iff w w' hcw hcw'] at hfaces
  exact ⟨hq,hr,hk,w,w',hfw,hfw',he,hfaces,by rw [hw, hw']⟩

end OAI.Geometry.PlaneColoring.Band.Air
