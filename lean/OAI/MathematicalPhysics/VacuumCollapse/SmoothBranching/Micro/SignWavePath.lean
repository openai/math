module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignEgPath

/-!
# Path calculus for sign frames

Use `FrameOn b s T F` (e.g. `WaveJetOn.frameOn`). This encapsulates
the frame path regularity and the fact that it acts between wave
spaces at level r+s and Sobolev spaces at level r (for every standard r).
It's agnostic of any specific equation.

* `FrameOn`: `.encode_*` maps paths to frame variables
  (including `encode_deriv` and `encode_eqn` for evolution equations);
  `.decode_*` for the reverse direction. Also adapters to
  `IsFrame` etc.
* `FrameSize` at an instant. Also compares orders of
  generators via `SignFrame.signed`.
* `WaveJetOn.signedModel_cont`: in the model, the signed generator
  is entry-continuous.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll RealArith

open Ultra Set

variable {n : ℕ} {I : Type}

structure FrameSize (b : Budget) (s : ℝ) (F : Hy (SignFrame n I)) : Prop where
  d (r : ℝ) : OBd b (waveWt (r+s)) (vsob r) F.D 1
  e (r : ℝ) : OBd b (vsob r) (waveWt (r+s)) F.E 1
  dd (r : ℝ) : OBd b (waveWt (r+s)) (vsob r) F.Ddot 1

structure FrameOn (b : Budget) (s : ℝ) (T : Hy (Set ℝ)) (F : Hy (ℝ → SignFrame n I)) :
    Prop where
  convex : Ev (Convex ℝ T)
  regular : Ev (FrameRegular T F)
  size {u : Hy ℝ} : Ev (u ∈ T) → FrameSize b s (F u)

variable {b : Budget} {s r t : ℝ}

/-! ## At a single time -/

lemma SignFrame.decode (F : SignFrame n I) (G : Op (WaveIdx n I) (WaveIdx n I)) :
    (F.Edot + F.E ∘ₗ F.signed G) ∘ₗ F.D = G := by
  refine LinearMap.ext fun x => ?_
  change F.Edot (F.D x) + F.E (F.signed G (F.D x)) = _
  rw [F.decoded, F.E_D]

lemma SignFrame.decode_sub (F : SignFrame n I) (G H : Op (WaveIdx n I) (WaveIdx n I)) :
    F.E ∘ₗ (F.signed G - F.signed H) ∘ₗ F.D = G - H := by
  rw [signed_sub]
  refine LinearMap.ext fun _ => ?_
  simp only [LinearMap.comp_apply, E_D]

namespace FrameSize

variable {F : Hy (SignFrame n I)} {G H : Hy (Op (WaveIdx n I) (WaveIdx n I))}

lemma de (h : FrameSize b s F) (r : ℝ) :
    OBd b (vsob r) (waveWt (r+s)) F.Edot 1 :=
  ((h.e r).paste ((h.dd r).paste (h.e r))).neg

lemma mono (h : FrameSize b s F) {b' : Budget} (hb : b ≤ b') :
    FrameSize b' s F :=
  ⟨fun r => (h.d r).mono hb, fun r => (h.e r).mono hb, fun r => (h.dd r).mono hb⟩

lemma signed_iff (h : FrameSize b s F) (ht : t ≤ r) :
    OBd b (vsob r) (vsob t) (F.signed G) 1 ↔
      OBd b (waveWt (r+s)) (waveWt (t+s)) G 1 :=
  ⟨fun hb =>
    ((((h.de t).weight_le (.of_forall (vsob_mono ht)) (.of_forall le_rfl)).add
      ((h.e t).paste hb)).paste (h.d r)).congr (.of_forall (F.decode G)),
   fun hb =>
    (((h.dd t).weight_le (.of_forall (waveWt_mono (by rarith [ht]))) (.of_forall le_rfl)).add
      ((h.d t).paste hb)).paste (h.e r)⟩

lemma signed_sub_iff (h : FrameSize b s F)
    {R : Hy ℝ → Hy ℝ → Prop} [GRel R b] {c : Hy ℝ} (r t : ℝ) :
    RBd R (vsob r) (vsob t) (F.signed G - F.signed H) c ↔
      RBd R (waveWt (r+s)) (waveWt (t+s)) (G-H) c :=
  ⟨fun hb => ((h.e t).paste_right (hb.paste (h.d r))).congr
      (.of_forall (F.decode_sub G H)),
   fun hb => ((h.d t).paste_right (hb.paste (h.e r))).congr
      (.of_forall (F.signed_sub G H).symm)⟩

lemma decode_bd (h : FrameSize b s F) (hG : OrdOp b 1 (F.signed G))
    (r t : ℝ) (ht : t + 1 ≤ r := by rarith) :
    OBd b (waveWt r) (waveWt t) G 1 := by
  have hs : OBd b (vsob (r-s)) (vsob (t-s)) (F.signed G) 1 :=
    let ⟨C,hC,hb⟩ := hG (t-s)
    ⟨C, hb.mono (fun h => h.wmono (vsob_mono (by rarith [ht])) le_rfl), hC⟩
  simpa only [sub_add_cancel] using (h.signed_iff (by rarith [ht])).mp hs

lemma encode_bd (h : FrameSize b s F)
    (hG : ∀ t : ℝ, OBd b (waveWt (t+1)) (waveWt t) G 1) :
    OrdOp b 1 (F.signed G) :=
  fun t =>
    have : OBd b (waveWt ((t+1)+s)) (waveWt (t+s)) G 1 := by
      rw [add_right_comm]
      exact hG _
    let ⟨C,hb,hC⟩ := (h.signed_iff (by rarith)).mpr this
    ⟨C,hC,hb⟩

lemma d_le (h : FrameSize b s F) (r t : ℝ) (le : t + s ≤ r := by rarith) :
    OBd b (waveWt r) (vsob t) F.D 1 :=
  (h.d t).weight_le (.of_forall (waveWt_mono le)) (.of_forall le_rfl)

lemma e_le (h : FrameSize b s F) (r t : ℝ) (le : t ≤ r + s := by rarith) :
    OBd b (vsob r) (waveWt t) F.E 1 :=
  (h.e r).weight_le (.of_forall le_rfl) (.of_forall (waveWt_mono le))

end FrameSize

lemma GoodFrame.size [Fintype I] [DecidableEq I] [SignFrameAPI]
    {w : Hy (WC n I)} {F : Hy (SignFrame n I)} (h : GoodFrame b s w F) :
    FrameSize b s F :=
  ⟨h.bdD, h.bdE, h.bdDdot⟩

lemma FrameRegular.isFrame {R : Set ℝ} {F : ℝ → SignFrame n I} (h : FrameRegular R F) :
    IsFrame R (fun u => (F u).D) (fun u => (F u).Ddot) (fun u => (F u).E) :=
  ⟨h.derivD, h.contDdot, fun u _ => (F u).E_D, fun u _ => (F u).D_E⟩

/-! ## Along an interval -/

variable {T : Hy (Set ℝ)}

namespace FrameOn

variable {F : Hy (ℝ → SignFrame n I)} {G : Hy (ℝ → Op (WaveIdx n I) (WaveIdx n I))}
variable (h : FrameOn b s T F)
include h

lemma mono {b' : Budget} (hb : b ≤ b') : FrameOn b' s T F :=
  ⟨h.convex, h.regular, fun hu => (h.size hu).mono hb⟩

lemma restrict {S : Hy (Set ℝ)} (hs : Ev (S ⊆ T)) (hc : Ev (Convex ℝ S)) :
    FrameOn b s S F :=
  ⟨hc, filter_all _ => (¡h.regular).restrict ¡hs,
    fun hu => h.size (filter_all _ => (¡hs) ¡hu)⟩

lemma isFrame :
    Ev (IsFrame T (fun u => (F u).D) (fun u => (F u).Ddot) (fun u => (F u).E)) :=
  h.regular.mono FrameRegular.isFrame

lemma uniform (r : ℝ) :
    ∃ K : Hy ℝ, K ≲[b] 1 ∧ Ev (0 ≤ K ∧
      BdOn T (waveWt (r+s)) (vsob r) (fun u => (F u).D) K ∧
      BdOn T (waveWt (r+s)) (vsob r) (fun u => (F u).Ddot) K ∧
      BdOn T (vsob r) (waveWt (r+s)) (fun u => (F u).E) K) := by
  obtain ⟨_,h₁,h₀,hd⟩ := rbd_uniform (A := fun u => (F u).D) fun _ hu => (h.size hu).d r
  obtain ⟨_,h₂,_,hd'⟩ := rbd_uniform (A := fun u => (F u).Ddot) fun _ hu => (h.size hu).dd r
  obtain ⟨_,h₃,_,he⟩ := rbd_uniform (A := fun u => (F u).E) fun _ hu => (h.size hu).e r
  exact ⟨_, h₁.max (h₂.max h₃), filter_all _ =>
    ⟨le_max_of_le_left ¡h₀, (¡hd).mono (le_max_left ..),
     (¡hd').mono (le_max_of_le_right (le_max_left ..)),
     (¡he).mono (le_max_of_le_right (le_max_right ..))⟩⟩

lemma maps (r : ℝ) :
    Ev (FrameMaps T (waveWt (r+s)) (vsob r)
      (fun u => (F u).D) (fun u => (F u).Ddot) (fun u => (F u).E)) :=
  let ⟨_,_,hb⟩ := h.uniform r
  hb.mono fun hb => ⟨hb.2.1.mapsOn, hb.2.2.1.mapsOn, hb.2.2.2.mapsOn⟩

lemma maps_wave (r : ℝ) :
    Ev (FrameMaps T (waveWt r) (vsob (r-s))
      (fun u => (F u).D) (fun u => (F u).Ddot) (fun u => (F u).E)) := by
  simpa only [sub_add_cancel] using h.maps (r-s)

lemma level (hG : SkewOn b T (fun u => (F u).signed (G u))) (r : ℝ) :
    ∃ K : Hy ℝ, K ≲[b] 1 ∧ Ev (0 < K ∧ FrameLevel T (waveWt (r+s)) (vsob r) G
      (fun u => (F u).D) (fun u => (F u).Ddot) (fun u => (F u).E) K K) :=
  let ⟨_,hk,hb⟩ := h.uniform r
  let ⟨_,hc,h₀,he⟩ := hG.energyLE r
  ⟨_, hk.max hc, filter_all _ => ⟨lt_max_of_lt_right ¡h₀,
    FrameLevel.mono ⟨(¡hb).2.1, (¡hb).2.2.1, (¡hb).2.2.2, ¡he⟩
      (le_max_left ..) (le_max_right ..)⟩⟩

lemma maps_gen (hG : OrdOn b 1 T (fun u => (F u).signed (G u))) (r t : ℝ)
    (ht : t + 1 ≤ r := by rarith) :
    Ev (MapsOn T (waveWt r) (waveWt t) G) :=
  let ⟨_,_,_,hb⟩ := rbd_uniform (A := G) fun u hu => (h.size hu).decode_bd (hG u hu) r t ht
  hb.mono BdOn.mapsOn

lemma signed_cont_of_maps (hr : t ≤ r) (hg : Ev (MapsOn T (waveWt r) (waveWt t) G))
    (hc : Ev (EntryContinuousOn T G)) :
    Ev (EntryContinuousOn T (fun u => (F u).signed (G u))) :=
  filter_all _ => (¡h.isFrame).cont_gen ¡h.convex ¡(h.maps_wave r) ¡(h.maps_wave t)
    (waveWt_mono hr) ¡hg ¡hc

lemma signed_cont (hG : OrdOn b 1 T (fun u => (F u).signed (G u)))
    (hc : Ev (EntryContinuousOn T G)) :
    Ev (EntryContinuousOn T (fun u => (F u).signed (G u))) :=
  h.signed_cont_of_maps zero_le_one (h.maps_gen hG 1 0) hc

/-! ## Encoding -/

variable {R : Hy ℝ → Hy ℝ → Prop} {c : Hy ℝ}
variable {y z f : Hy (Traj (WaveIdx n I))}

lemma encode_fits (hy : Ev (FitsOn T (waveWt r) y)) (t : ℝ)
    (ht : t + s ≤ r := by rarith) :
    Ev (FitsOn T (vsob t) (fun u => (F u).D (y u))) :=
  filter_all _ => (¡(h.maps t)).change.ap ((¡hy).wmono (waveWt_mono ht))

lemma encode_mem (hy : Ev ((wpg T (waveWt r)).mem y)) (t : ℝ)
    (ht : t + s ≤ r := by rarith) :
    Ev ((wpg T (vsob t)).mem (fun u => (F u).D (y u))) :=
  filter_all _ => (¡h.isFrame).apply_mem ¡h.convex ¡(h.maps t)
    (wpg_mem_mono ¡hy (waveWt_mono ht))

lemma encode_gbound [GRel R b] (hy : GBound R (wpg T (waveWt r)) y c) (t : ℝ)
    (ht : t + s ≤ r := by rarith) :
    GBound R (wpg T (vsob t)) (fun u => (F u).D (y u)) c :=
  path_ap_gbound (fun _ hu => (h.size hu).d_le r t ht) hy
    ((h.encode_mem hy.mem t ht).mono pg_cont)

lemma encode_chain (hy : Ev (FitsOn T (waveWt r) y)) (hz : Ev (FitsOn T (waveWt t) z))
    (dy : Ev (PathDerivOn T y z)) :
    Ev (PathDerivOn T (fun u => (F u).D (y u))
      (fun u => (F u).Ddot (y u) + (F u).D (z u))) :=
  have hm := h.maps_wave (min r t)
  filter_all _ => (¡h.regular).derivD.apply ¡h.convex (¡hm).change (¡hm).rate ¡dy
    ((¡hy).wmono (waveWt_mono (min_le_left ..))) ((¡hz).wmono (waveWt_mono (min_le_right ..)))

lemma encode_deriv (hy : Ev (FitsOn T (waveWt r) y))
    (hy' : Ev (FitsOn T (waveWt t) (fun u => G u (y u) + f u)))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u) + f u))) :
    Ev (PathDerivOn T (fun u => (F u).D (y u))
      (fun u => (F u).signed (G u) ((F u).D (y u)) + (F u).D (f u))) :=
  (h.encode_chain hy hy' dy).mono fun h =>
    h.congr_deriv fun _ _ => by simp only [SignFrame.signed_D, map_add, add_assoc]

lemma encode_eqn (hG : OrdOn b 1 T (fun u => (F u).signed (G u)))
    (hy : Ev (FitsOn T (waveWt r) y)) (hf : Ev (FitsOn T (waveWt t) f))
    (dy : Ev (PathDerivOn T y (fun u => G u (y u) + f u))) :
    Ev (PathDerivOn T (fun u => (F u).D (y u))
      (fun u => (F u).signed (G u) ((F u).D (y u)) + (F u).D (f u))) :=
  have hm := h.maps_gen hG r (min (r-1) t) (le_sub_iff_add_le.mp (min_le_left ..))
  h.encode_deriv hy
    (filter_all _ => ((¡hm).ap ¡hy).add ((¡hf).wmono (waveWt_mono (min_le_right ..))))
    dy

/-! ## Decoding -/

lemma decode_fits (hy : Ev (FitsOn T (vsob r) y)) (t : ℝ)
    (ht : t ≤ r + s := by rarith) :
    Ev (FitsOn T (waveWt t) (fun u => (F u).E (y u))) :=
  filter_all _ => ((¡(h.maps r)).inv.ap ¡hy).wmono (waveWt_mono ht)

lemma decode_mem (hy : Ev ((wpg T (vsob r)).mem y)) (t : ℝ)
    (ht : t ≤ r + s := by rarith) :
    Ev ((wpg T (waveWt t)).mem (fun u => (F u).E (y u))) :=
  have hm := h.maps r
  filter_all _ => wpg_mem_mono
    ((¡h.regular).derivE.wpg_mem ¡h.convex (¡hm).inv (¡hm).symm.rate ¡hy)
    (waveWt_mono ht)

lemma decode_gbound [GRel R b] (hy : GBound R (wpg T (vsob r)) y c) (t : ℝ)
    (ht : t ≤ r + s := by rarith) :
    GBound R (wpg T (waveWt t)) (fun u => (F u).E (y u)) c :=
  path_ap_gbound (fun _ hu => (h.size hu).e_le r t ht) hy
    ((h.decode_mem hy.mem t ht).mono pg_cont)

lemma decode_chain (hy : Ev (FitsOn T (vsob r) y)) (hz : Ev (FitsOn T (vsob t) z))
    (dy : Ev (PathDerivOn T y z)) :
    Ev (PathDerivOn T (fun u => (F u).E (y u))
      (fun u => (F u).Edot (y u) + (F u).E (z u))) :=
  have hm := h.maps (min r t)
  filter_all _ => (¡h.regular).derivE.apply ¡h.convex (¡hm).inv (¡hm).symm.rate ¡dy
    ((¡hy).wmono (vsob_mono (min_le_left ..))) ((¡hz).wmono (vsob_mono (min_le_right ..)))

lemma decode_deriv (hy : Ev (FitsOn T (vsob r) y))
    (hy' : Ev (FitsOn T (vsob t) (fun u => (F u).signed (G u) (y u) + f u)))
    (dy : Ev (PathDerivOn T y (fun u => (F u).signed (G u) (y u) + f u))) :
    Ev (PathDerivOn T (fun u => (F u).E (y u))
      (fun u => G u ((F u).E (y u)) + (F u).E (f u))) :=
  (h.decode_chain hy hy' dy).mono fun h =>
    h.congr_deriv fun _ _ => by simp only [map_add, ← add_assoc, SignFrame.decoded]

lemma decode_eqn (hG : OrdOn b 1 T (fun u => (F u).signed (G u)))
    (hy : Ev (FitsOn T (vsob r) y)) (hf : Ev (FitsOn T (vsob t) f))
    (dy : Ev (PathDerivOn T y (fun u => (F u).signed (G u) (y u) + f u))) :
    Ev (PathDerivOn T (fun u => (F u).E (y u))
      (fun u => G u ((F u).E (y u)) + (F u).E (f u))) :=
  have h1 := hG.ap_fits hy (min (r-1) t) (le_sub_iff_add_le.mp (min_le_left ..))
  h.decode_deriv hy
    (filter_all _ => (¡h1).add ((¡hf).wmono (vsob_mono (min_le_right ..))))
    dy

end FrameOn

/-! ## Using sign models -/

namespace WaveJetOn

variable [Fintype I] {k : ℕ} {w : Hy (ℝ → ℕ → WC n I)}
variable {m0 m1 : Hy (ℝ → ℕ → MSym n I I)}
variable [SignChoice] [SignAPI] [SignFrameAPI]

lemma boostFrameOn (hw : WaveJetOn b k T w)
    (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1) (s : ℝ) :
    FrameOn b s T (fun u => jetBoostFrame k s (w u) (m0 u) (m1 u)) where
  convex := hw.conn.mono fun h => h.convex
  regular := hw.boost_regular h0 h1 s
  size hu := by
    classical
    exact ((hw.ok hu).boost (h0.ok hu) (h1.ok hu) s).size

variable [SignSymbolAPI]

lemma frameOn (hw : WaveJetOn b k T w) (s : ℝ) :
    FrameOn b s T (fun u => jetWaveFrame k s (w u)) :=
  hw.boostFrameOn ExtraJetOn.zero ExtraJetOn.zero s

variable [EgBaseAPI]

omit [SignFrameAPI] [SignSymbolAPI] in
lemma signedBoost_skew (hw : WaveJetOn b k T w)
    (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1) (s : ℝ) :
    SkewOn b T (fun u =>
      (jetBoostFrame k s (w u) (m0 u) (m1 u)).signed
        ((w u 0).boostedModel (m0 u 0) (m1 u 0))) := by
  classical
  exact fun _ hu => ((hw.ok hu).boost (h0.ok hu) (h1.ok hu) s).signed.skew

omit [SignFrameAPI] in
lemma signedModel_skew (hw : WaveJetOn b k T w) (s : ℝ) :
    SkewOn b T (fun u => (jetWaveFrame k s (w u)).signed (w u 0).modelGen) := by
  classical
  exact fun _ hu => ((hw.ok hu).model s).signed.skew

lemma signedBoost_cont (hw : WaveJetOn b k T w)
    (h0 : ExtraJetOn b k 1 T m0) (h1 : ExtraJetOn b k 0 T m1) (s : ℝ) :
    Ev (EntryContinuousOn T (fun u =>
      (jetBoostFrame k s (w u) (m0 u) (m1 u)).signed
        ((w u 0).boostedModel (m0 u 0) (m1 u 0)))) :=
  (hw.boostFrameOn h0 h1 s).signed_cont (hw.signedBoost_skew h0 h1 s).ord
    (hw.boostedModel_cont h0 h1)

lemma signedModel_cont (hw : WaveJetOn b k T w) (s : ℝ) :
    Ev (EntryContinuousOn T
      (fun u => (jetWaveFrame k s (w u)).signed (w u 0).modelGen)) :=
  (hw.frameOn s).signed_cont (hw.signedModel_skew s).ord hw.modelGen_cont

end WaveJetOn

/-! ## From first derivatives -/

open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed FastC
sb_fix_matrix

variable [Fintype I]

lemma waveJetOn_pathC1 {w w' : Hy (ℝ → WC n I)} {M : Hy ℝ}
    (hn : n ≤ 4) (hT : Ev (IsPreconnected T))
    (hw : Ev (WC.PathC1 T 50000 M w w')) (hM : M ≲[b] 1) :
    WaveJetOn b 0 T (fun u j => if j = 0 then w u else w' u) where
  conn := hT
  ok hu :=
    ⟨⟨hn, ⟨M, filter_all _ => (¡hw).tor _ ¡hu, hM⟩,
      M, hM, filter_all _ => (¡hw).hyp _ ¡hu⟩,
     fun j _ => match j with
     | 0 => ⟨M, filter_all _ => (¡hw).tor _ ¡hu, hM⟩
     | _+1 => ⟨M, filter_all _ => (¡hw).tor' _ ¡hu, hM⟩⟩
  cont j _ := match j with
    | 0 => hw.mono fun h => h.cont
    | _+1 => hw.mono fun h => h.cont'
  deriv j hj := by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact hw.mono fun h u hu x => h.deriv x u hu

variable {k : ℕ} {w : Hy (ℝ → ℕ → WC n I)}

lemma WaveJetOn.uniform_tor (h : WaveJetOn b k T w) (j : ℕ) (hj : j ≤ k+1) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (0 ≤ M) ∧ Ev (∀ u ∈ T, TorBall (sob 50000) (w u j) M) :=
  (torGauge_evValid (sob 50000)).uniform_const (fun u => u ∈ T) (fun u => w u j) 1
    fun _ hu => (h.ok hu).tor j hj

lemma WaveJetOn.pathC1 (h : WaveJetOn b k T w) :
    ∃ M : Hy ℝ, M ≲[b] 1 ∧ Ev (WC.PathC1 T 50000 M (fun u => w u 0) (fun u => w u 1)) := by
  obtain ⟨_,ha,_,hp⟩ := b.uniform_mono (fun u => u ∈ T) (fun u => (w u 0).Hyp)
    (.of_forall fun _ _ _ hle h => h.mono hle) fun _ hu => (h.ok hu).base.hyp
  obtain ⟨_,hd,_,h₀⟩ := h.uniform_tor 0 (Nat.zero_le _)
  obtain ⟨_,he,_,h₁⟩ := h.uniform_tor 1 (Nat.succ_pos k)
  exact ⟨_, ha.max (hd.max he), filter_all _ => {
    hyp u hu := ((¡hp) u hu).mono (le_max_left ..)
    tor u hu := ((¡h₀) u hu).mono (le_max_of_le_right (le_max_left ..))
    tor' u hu := ((¡h₁) u hu).mono (le_max_of_le_right (le_max_right ..))
    cont := ¡(h.cont 0 (Nat.zero_le _))
    cont' := ¡(h.cont 1 (Nat.succ_pos k))
    deriv x u hu := (¡(h.deriv 0 (Nat.zero_le _))) u hu x
  }⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
