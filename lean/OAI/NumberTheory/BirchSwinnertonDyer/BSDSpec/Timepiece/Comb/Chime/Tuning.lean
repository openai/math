module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Tonal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Actual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Total
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Geometry.Mix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Focus.Palette

/-!
# Masks on four axes

Read calibration from actual frames on the quartet. Transport to a new system by stamps.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open _root_.CategoryTheory CategoryTheory BSD.SharedCat BSD.P3.Radial Filter
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}
variable {I : Type} [Fintype I]

namespace Chime

open Focus
variable [Length.Complete C] {G : Grid (End X)} {W : Weft G} {F : G.Frame (Fin 4)}
variable {C' : Type*} [Category* C'] [Abelian C'] [Length C'] {Y : C'}
variable {N : Net I Y} {q : Quartet I}

/-- Transport of the operators needed from a quartet. -/
structure Reeds (W : Weft G) (F : G.Frame (Fin 4)) (N : Net I Y) (q : Quartet I) where
  frames : ℕ → G.Frame I
  along (n) : (frames n).along q = F
  stamp : Stamp (LM I (End X)) (LM I (End Y))
  wr (e r a) : stamp.Says (fun n => (W.net (frames n)).wr e r a) (N.wr e r a)
  cut (s) : stamp.Says (fun n => (W.net (frames n)).cut s) (N.cut s)
  reach (m : LM (Fin 4) (End X)) : F.Supported m →
    ∃ y, stamp.Says (fun _ => onAxes q m) y

namespace Reeds

variable (T : Reeds W F N q)
variable {e : Edge (Fin 4)} {m : LM Bool (End X)} {y : LM I (End Y)}

abbrev Played (e : Edge (Fin 4)) (m : LM Bool (End X)) (y : LM I (End Y)) :=
  T.stamp.Says (fun _ => onAxes q (onAxes e.emb m)) y

lemma play (h : (F.along e.emb).Supported m) : ∃ y, T.Played e m y :=
  T.reach _ h.onAxes

lemma edge (n) (e : Edge (Fin 4)) :
    (T.frames n).along (e.map q).emb = F.along e.emb := by
  rw [Edge.emb_map]
  exact congrArg (fun f => f.along e.emb) (T.along n)

lemma spectator (h : T.Played e m y) (hm : (F.along e.emb).Supported m)
    {i} (hi : (e.map q).Away i) : N.Level y (ax i) := by
  intro a
  refine (h.mul (T.cut _)).eq ((T.cut _).mul h) fun n => ?_
  rw [← LM.onAxes_trans, ← Edge.emb_map]
  exact (T.frames n).level_spectator _ (by rw [T.edge]; exact hm)
    ((Edge.away_iff _ _).mp hi) a

lemma filtered (h : T.Played e m y) (hm : (F.along e.emb).Supported m)
    (hf : Loss (F.along e.emb) m 0) : N.Raises y total 0 := by
  intro a
  refine ((T.cut _).mul (h.mul (T.cut _))).eq (h.mul (T.cut _)) fun n => ?_
  rw [← LM.onAxes_trans, ← Edge.emb_map]
  exact ((T.frames n).raises_onAxes_total _ (by rw [T.edge]; exact hm)).mpr
    (by rw [T.edge]; exact hf.raises_zero) a

lemma band (h : T.Played e m y) {a b}
    (fix : m * (F.along e.emb).strip false a b = (F.along e.emb).strip false a b) :
    y * N.cut (slab (ax (q e.i)) a b) = N.cut (slab (ax (q e.i)) a b) := by
  refine (h.mul (T.cut _)).eq (T.cut _) fun n => ?_
  rw [← LM.onAxes_trans, ← Edge.emb_map]
  have strip := (T.frames n).onAxes_strip_eq (e.map q).emb false a b
  rw [T.edge, (T.frames n).strip_eq, Edge.emb_false] at strip
  have : onAxes (e.map q).emb _ =
      (W.net (T.frames n)).cut (slab (ax (q e.i)) a b) := strip
  rw [← this, ← map_mul, fix]

lemma restrict (h : T.Played e m y) {r}
    (hu : m * (W.slot (F.along e.emb) r).rep = m) :
    y * N.wr (e.map q) r 0 = y := by
  refine (h.mul (T.wr _ _ _)).eq h fun n => ?_
  rw [← LM.onAxes_trans, ← Edge.emb_map, W.net_wr, T.edge, ← map_mul]
  exact congrArg _ hu

lemma eigen {r} (V : Slot (F.along e.emb) r) {a s}
    (hs : T.Played e (V.write false a) s)
    (h : T.Played e m y) {n : ℕ} (hv : V.rep * m = n • V.rep) (u) :
    s.act (y.act u) = n • s.act u := by
  have k : s * y = n • s := by
    refine (hs.mul h).eq (hs.nsmul n) fun _ => ?_
    rw [← map_mul, ← map_mul, ← map_nsmul, ← map_nsmul, ← V.common false a false 0,
      mul_assoc]
    unfold Slot.rep at hv
    rw [hv, mul_smul_comm]
  rw [← LM.act_mul, k, LM.act_nsmul]

abbrev q₀ : Quartet (Fin 4) := .refl _

variable {x : Bool → LM I (End Y)}

lemma hear {m : Bool → LM Bool (End X)} (h : ∀ b, T.Played q₀.ik (m b) (x b))
    {H R l : ℝ} (hl : 2*R ≤ l) {i j : ℕ}
    (on : OnBranch (W.slot (F.along q₀.ik.emb) (1+H)) (m false) (m true) l i j) :
    ∃ S, Hear N q x H R i j S := by
  obtain ⟨r, hr, V, hV, h₀, h₁⟩ := on
  obtain ⟨s, hs⟩ := T.play (V.supported false (-R))
  have filt := T.filtered hs (V.supported _ _) (V.filtered _ _)
  have via : s * N.wr q.ik (1+H) 0 = s := T.restrict hs (hV.write ..)
  refine ⟨s.act.toAddMonoidHom, ?_, ?_, ?_,
    fun _ => T.eigen V hs (h false) h₀ _, fun _ => T.eigen V hs (h true) h₁ _⟩
  · intro _ _ hu
    simpa using filt.depth hu
  · intro u hu
    have hu' : (N.cut (slab (ax (q q₀.ik.i)) (-R) (-R + r))).act u = u :=
      N.zone.mp (hu.mono (fun _ hv => mem_slab.mpr ⟨hv.1, hv.2.trans_le (by linarith)⟩))
    change s.act u = _
    rw [← hu', ← LM.act_mul, T.band hs (V.fix ..)]
  · intro u
    change s.act _ = s.act _
    rw [← LM.act_mul, via]

lemma spoke (H K) :
    T.stamp.Says (fun _ => onAxes q (spokes (W.net F) q₀ H K)) (spokes N q H K) := by
  have k (e : Edge (Fin 4)) (r a) :
      T.stamp.Says (fun _ => onAxes q ((W.net F).wr e r a)) (N.wr (e.map q) r a) := by
    have w := T.wr (e.map q) r a
    simpa only [W.net_wr_map, T.along] using w
  unfold spokes
  simp only [map_mul]
  exact ((k _ _ _).mul (k _ _ _)).mul (k _ _ _)

lemma cocycle
    {m : (Bool ↪ Fin 4) → ℝ → LM Bool (End X)} (h : AddMask W F m)
    {x y a b : LM I (End Y)} {H}
    (hx : T.Played q₀.ij (m q₀.ij.emb (1+1)) x)
    (hy : T.Played q₀.ik (m q₀.ik.emb (1+H)) y)
    (ha : T.Played q₀.jz.rev (m q₀.jz.rev.emb 1) a)
    (hb : T.Played q₀.kz.rev (m q₀.kz.rev.emb H) b)
    (K) : spokes N q H K * (x - y) = spokes N q H K * (a - b) := by
  have k := T.spoke H K
  refine (k.mul (hx.sub hy)).eq (k.mul (ha.sub hb)) fun _ => ?_
  simp only [← map_sub, ← map_mul]
  rw [mul_sub,
    h.factor q₀.through_ij (spokes_i ..) (spokes_j ..),
    h.factor q₀.through_ik (spokes_i ..) (spokes_k ..),
    ← mul_sub, add_sub_add_left_eq_sub]

include T in
theorem chimes (h : Calibrated W F) : N.Chimes q := by
  obtain ⟨m, n, hm, hn, both⟩ := h
  let masks (c : Bool) := if c then n else m
  have hmasks (c) : AddMask W F (masks c) := by cases c; exact hm; exact hn
  have supp (e : Edge (Fin 4)) (r) (c) :
      (F.along e.emb).Supported (masks c e.emb r) := by
    cases c
    · exact ((both e.emb).1 r).1
    · exact ((both e.emb).1 r).2
  choose op play using fun e r c => T.play (supp e r c)
  have spec (e r) : MasksAt N (e.map q) (op e r) :=
    fun c _ => T.spectator (play ..) (supp e r c)
  refine ⟨op q₀.ij (1+1), fun R => ?_⟩
  let l := max (2*R) 3
  have hl : 2*R ≤ l := le_max_left ..
  obtain ⟨r, hr, k⟩ := (both q₀.ik.emb).2 l
  obtain ⟨H, rfl⟩ : ∃ H, r = 1 + H := ⟨r-1, by ring⟩
  refine ⟨H, by linarith [show (3 : ℝ) ≤ l from le_max_right ..],
    op q₀.ik (1+H), fun c => op q₀.jz.rev 1 c - op q₀.kz.rev H c,
    spec q₀.ij _, spec q₀.ik _, ?_, ?_,
    T.hear (play _ _) hl k.1, T.hear (play _ _) hl k.2.1, T.hear (play _ _) hl k.2.2⟩
  · intro c
    exact (spec _ _ _ _ ⟨q.ne_iz, q.ne_ij⟩).sub (spec _ _ _ _ ⟨q.ne_iz, q.ne_ik⟩)
  · intro c
    exact T.cocycle (hmasks c) (play ..) (play ..) (play ..) (play ..)

end Reeds

end Chime

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
