module
public import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Gate

/-! Least receivers ("spots"). -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Drum
open Sheet Coh OAI.NumberTheory.HeckeWeil.AR

variable {W : Coh} [W.Here] (D : Drum W)

/-- Tape language on screen; free at every width, reads onto for prefixes,
into for suffixes, and stops after N. -/
structure Screen (H : Strip W) (N : ℝ) : Prop where
  free (w) : W.Free (D.T w) (H w)
  tree : D.tape.Tree H
  stops : D.tape.Stops H N

/-- Least free receiver of all arrivals at one level. -/
def spot (U : Thread W) (s w : ℝ) : W.G.Back.Cut :=
  Classical.epsilon fun X => IsLeast {X | D.Receiver U w s X} X

attribute [wt_fwd] Screen.free

variable {D} (h : D.Good) {H K : Strip W} {N M : ℝ} {s t u w : ℝ}

omit [W.Here] in
theorem Screen.mono (x : D.Screen H N) (l : N ≤ M) : D.Screen H M :=
  ⟨x.free, x.tree, x.stops.mono l⟩

include h

theorem Good.screen_bot [BackAPI] (N) : D.Screen ⊥ N where
  free _ := (h.neutral _).free_bot
  tree := Reel.tree_of (fun _ => bot_le) (by simp) (by simp)
  stops := by simp [Reel.Stops]

omit h [W.Here] in
theorem Screen.sup [BackAPI] (x : D.Screen H N) (y : D.Screen K N) :
    D.Screen (H ⊔ K) N :=
  ⟨fun w => (x.free w).sup (y.free w), x.tree.sup y.tree, x.stops.sup y.stops⟩

theorem Good.screen_join [BackAPI] {ι : Type*} (S : Finset ι) (f : ι → Strip W)
    (hf : ∀ i ∈ S, D.Screen (f i) N) : D.Screen (S.sup f) N :=
  Finset.sup_induction (p := fun X => D.Screen X N)
    (h.screen_bot N) (fun _ x _ y => x.sup y) hf

theorem Good.tape_bot [BackAPI] (hw : w ≤ 0) :
    D.tape.full w = ⊥ := by
  rw [tape_full, ← Cut.len_eq_zero, Ob.len_full, W.rk_H, h.rank_T', max_eq_right hw, mul_zero]

theorem Screen.bot [BackAPI] (x : D.Screen H N) (hw : w ≤ 0) :
    H w = ⊥ :=
  le_bot_iff.mp (((x.free w).le).trans_eq (h.tape_bot hw))

theorem Screen.len_eq [BackAPI] (x : D.Screen H N) (hn : 0 ≤ N) (hw : N ≤ w) :
    len (H w) = len (H N) :=
  x.stops.len_eq x.tree h.tape hn hw

theorem Screen.len_le [BackAPI] (x : D.Screen H N) (hn : 0 ≤ N) (hw : N ≤ w) (u) :
    len (H u) ≤ len (H w) := by
  rcases le_total u 0 with hu | hu
  · rw [x.bot h hu]; exact len_mono bot_le
  rcases le_total u w with l | l
  · exact x.tree.len_mono hu l
  rw [x.len_eq h hn hw, x.len_eq h hn (hw.trans l)]

namespace Good
variable [Reception] {U V : Thread W}

theorem least_spot (V w s) : IsLeast {X | D.Receiver V w s X} (D.spot V s w) :=
  Classical.epsilon_spec (Reception.least h V w s)

theorem receiver_spot (V w s) : D.Receiver V w s (D.spot V s w) :=
  (h.least_spot ..).1

@[wt] theorem free_spot (V s w) : W.Free (D.T w) (D.spot V s w) :=
  (h.receiver_spot ..).free

@[wt] theorem spot_bound (V s w) : D.spot V s w ≤ (W.H (D.T w)).full :=
  (h.free_spot ..).le

theorem receives_spot (V B w s) : D.Receives B (V B) w s (D.spot V s w) :=
  (h.receiver_spot ..).receives B

theorem spot_le {X} (x : W.Free (D.T w) X) (r : ∀ B, D.Receives B (U B) w s X) :
    D.spot U s w ≤ X :=
  (h.least_spot ..).2 ⟨x, r⟩

variable [BackAPI]

theorem spot_zero (V) : D.spot V 0 = ⊥ := by
  refine le_bot_iff.mp fun w => h.spot_le (h.neutral w).free_bot fun B d hd => ?_
  rw [h.arrival_zero]; exact bot_le

theorem spot_bot (s) : D.spot ⊥ s = ⊥ := by
  refine le_bot_iff.mp fun w => h.spot_le (h.neutral w).free_bot fun B d hd => ?_
  rw [Pi.bot_apply, h.arrival_bot hd]; exact bot_le

theorem spot_mono (v : ∀ B, D.Stable B (V B))
    (l : U ≤ V) (hs : 0 ≤ s) (t' : s ≤ t) :
    D.spot U s ≤ D.spot V t :=
  fun w => h.spot_le (by wt) fun B d hd =>
    (h.arrival_mono hd ((v B).regular _).le (l B w) hs t').trans
      (h.receives_spot _ _ _ _ d hd)

variable [BackLocal]

theorem map_spot_le {A : W.C.Ob} {Y} (y : W.Free A Y)
    {f : W.C.Back.Arr} (hf : f :ₒ (D.T w).back ⟶ A.back)
    (g : ∀ B d, 0 ≤ d →
      (D.v.bredArr d f).map (D.arrival d B (U B) w s) ≤ D.v.bar d A Y) :
    (W.Harr f).map (D.spot U s w) ≤ Y := by
  refine (Arr.map_le_iff_le_comap (by wt)).mpr
    (h.spot_le (y.comap (h.neutral _) hf) fun B d hd => ?_)
  rw [y.bar_comap (h.neutral _) hf D.v hd]
  exact (Arr.map_le_iff_le_comap (by wt)).mp (g B d hd)

theorem pre_spot (x : ∀ B, D.Stable B (U B)) (l : u ≤ w) (s) :
    (D.tape.pre w u).map (D.spot U s w) = D.spot U s u := by
  change (W.Harr (D.btrim ..)).map _ = _
  have hf := h.btrim_on D.q w u
  apply le_antisymm
  · refine h.map_spot_le (h.free_spot ..) hf fun B d hd => ?_
    rw [(x B).arrival_q h hd l]
    exact h.receives_spot _ _ _ _ d hd
  · exact h.spot_le ((h.free_spot ..).map (h.neutral _) hf) fun B d hd => by
      rw [(h.free_spot ..).bar_map (h.neutral _) hf _ hd, ← (x B).arrival_q h hd l]
      exact Arr.map_mono _ (h.receives_spot _ _ _ _ d hd)

theorem suf_spot (x : ∀ B, D.Stable B (U B)) (l : u ≤ w)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ w-u+t) :
    (D.tape.suf w u).map (D.spot U s w) ≤ D.spot U t u :=
  h.map_spot_le (h.free_spot ..) (h.btrim_on D.p w u) fun B d hd =>
    ((x B).arrival_p h hd l ht hs hst).trans (h.receives_spot _ _ _ _ d hd)

theorem screen_spot (x : ∀ B, D.Stable B (U B)) (hs : 0 ≤ s) :
    D.Screen (D.spot U s) s where
  free _ := h.free_spot ..
  tree := Reel.tree_of
    (fun _ => h.spot_bound ..)
    (fun _ l => h.pre_spot x l _)
    (fun _ l => h.suf_spot x l hs hs (by linarith))
  stops := by
    intro u w _ l hst
    exact le_bot_iff.mp ((h.suf_spot x l hs le_rfl (by simpa using hst)).trans (by
      rw [h.spot_zero]; exact le_rfl))

theorem len_spot_le {a} (x : D.Coherent U a) (hs : 0 ≤ s) (w) :
    len (D.spot U s w) ≤ D.ρ*s*a := by
  rcases hs.eq_or_lt with rfl | hs'
  · simp [h.spot_zero]
  obtain ⟨X, r, l⟩ := Reception.upper h x hs'
  exact ((h.screen_spot x.stable hs).len_le h hs le_rfl _).trans
    ((len_mono ((h.least_spot ..).2 r)).trans l)

end Good
end OAI.NumberTheory.BSD.RADCOM.C14.Drum
