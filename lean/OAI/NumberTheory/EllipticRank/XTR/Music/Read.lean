module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Lift
public import OAI.NumberTheory.EllipticRank.XTR.Music.Echo

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

/-- Test guarantee through (lower) precision. -/
def Plays (X : Sheet p V) :=
  ∀ b a g v w, permitted p.menu b g (play v) (play w) →
    (report X b a g v w / V.dim).val =ₐ[precision.v] ideal b a v w

theorem plays_of_fine {X : Sheet p V} (lx : Legal X)
    (pos : 0 < V.dim) (cost : fine X ≤ V.dim / 100) : Plays X := by
  intro b a g v w h
  have t : G.res price *
      |report X b a g v w / V.dim - G.res (ideal b a v w)| ≤ 2 := by
    have s : G.res price * |defect X b a g v w| ≤ 2 * V.dim := by
      cash [allowed lx (a:=a) h]
    rw [← div_le_iff₀ pos,mul_div_assoc,← abs_of_pos pos,← abs_div,
      defect, sub_div,mul_div_cancel_right₀ _ pos.ne'] at s
    exact s
  rtrop only [t]

theorem Plays.keep {X : Sheet p V} (h : Plays X) {g v w}
    (ok : permitted p.menu onBit g (play v) (play w)) :
    precision.Tiny ((ravg fun l =>
      (X v (relay g l)).d (X w l) ^ 2) / V.dim).val := by
  have t := h _ (find 0) _ _ _ ok
  simp only [report,hear,ideal,ite_eq_right off_ne] at t
  trop

variable {X : Sheet p V}

theorem ideal_law {v w : Temp p.I} {a}
    (mv : ∀ i, precision.Mod (v i))
    (mw : ∀ i, precision.Mod (w i))
    (ma : precision.Mod a) :
    ideal off (find a) (round v) (round w) =ₐ[precision.v]
      Normal.htail (sigma v w) a ^ 2 := by
  have s := Sigma.stable p.size mv mw (round_play _ mv) (round_play _ mw)
  rw [ideal,ite_eq_left rfl]
  suffices precision.Tiny (_ - _) from this
  rw [sq_sub_sq]
  trop [Sigma.mild p.size mv mw, finds ma,
    Normal.htail_lip (sigma v w) a
      (sigma (play (round v)) (play (round w))) (note (find a))]

theorem Plays.law (h : Plays X) (lx : Legal X) (box : ∀ v l, (X v l).box certRadius)
    (pos : 0 < V.dim)
    {v w : Temp p.I} {a}
    (mv : ∀ i, precision.Mod (v i))
    (mw : ∀ i, precision.Mod (w i))
    (ma : precision.Mod a) :
    ((ravg fun l =>
      (X (round v) l).tail (X (round w) l) (G.res a) ^ 2) / V.dim).val =ₐ[precision.v]
      Normal.htail (sigma v w) a ^ 2 := by
  have m : |G.res a - sound G (find a)| ≤ G.res step := by
    unfold sound; rtrop [finds ma]
  have t := shake_avg pos (fun l => close_self (box (round v) l))
    (fun l => close_self (box (round w) l)) (by rtrop) m off
  have p := h off (find a) 1 (round v) (round w) (.inl ⟨rfl,rfl⟩)
  simp only [hear,report,relay_id,↓reduceIte] at p t
  trop [ideal_law mv mw ma]

/-- Upgrade from key grid. -/
def toBook (h : Plays X) (lx : Legal X)
    (zero : ∀ l, X (round (tempZero p.I)) l = 0)
    (box : ∀ v l, (X v l).box certRadius)
    (pos : 0 < V.dim) : p.Book V where
  flag v := X (round v)
  legal := by legal
  zero := zero
  box _ l := box _ l
  law := h.law lx box pos
  cov {v} _ g := h.keep (.inr ⟨off_ne,.inl ⟨g,rfl,spin_eq ..⟩⟩)
  keep_pos s g want k := h.keep (.inr ⟨off_ne,
    .inr ⟨want,rfl,s,.inl ⟨play_indicator s (.inl rfl),k⟩⟩⟩)
  keep_neg s g want k := h.keep (.inr ⟨off_ne,
    .inr ⟨want,rfl,s,.inr ⟨play_indicator s (.inr rfl),k⟩⟩⟩)

variable {k' : HX.Sig receipt} {C' : HX receipt k'} {W : C'.Obj}
variable {u : Note p → V.Sub} {y : Note p → W.Sub}

theorem forward_grain (lu : Legal u) (h : Forwards (emit u) y) (v l) :
    Grained (fun a => y (choose v l a)) (grid receipt) where
  le r := h.mono (by rw [key_emit lu,key_emit lu]; exact (decode_grid lu v l).le r)
  full r := h.top (by rw [key_emit lu]; exact (decode_grid lu v l).full r)
  empty r := h.bot (by rw [key_emit lu]; exact (decode_grid lu v l).empty r)

/-- Full book in recipient guaranteed on transfer of emits. -/
theorem read (lu : Legal u) (pos : 0 < V.dim)
    (cost : fine (decode u) ≤ V.dim / 100)
    (ly : Legal y) (unit : W.dim = 1)
    (h : Forwards (emit u) y) :
    ∃ (book : p.Book W) (sel : Temp p.I → Track p → ℝˢ → Note p),
      Legal sel ∧ ∀ v l a, y (sel v l a) = (book.flag v l).cut a := by
  let Y : Sheet p W := fun v l => Flag.make _ _ (forward_grain lu h v l)
  have hy : Legal Y := by unfold Y; legal
  have grain (v l) : (Y v l).On (grid receipt) := Flag.make_on ..
  have matchLen (v l w m a b) :
      (both (decode u v l) (decode u w m) a b).val =ₐ[receipt.v]
        (both (Y v l) (Y w m) a b).val := by
    rw [both, ← key_emit lu, ← key_emit lu]
    exact (h.dim _ _).symm
  have plays : Plays Y := by
    intro b a g v w ok
    have r := cross_report (decode_grid lu) grain (by legal) hy matchLen b a g v w
    trop [plays_of_fine (by legal) pos cost b a g v w ok]
  refine ⟨toBook plays hy ?_ ?_ (by rw [unit]; exact zero_lt_one),
    (fun v => choose (round v)), by legal, fun _ _ _ => rfl⟩
  · intro l
    ext1 a; change y _ = _
    rw [Flag.cut_zero]
    split
    · apply h.top; rw [key_emit lu, decode_zero lu play_zero,Flag.cut_zero,ite_eq_left ‹_›]
    · apply h.bot; rw [key_emit lu, decode_zero lu play_zero,Flag.cut_zero,ite_eq_right ‹_›]
  · intro v l; simpa only [mesh.lo, mesh.hi] using (grain v l).within
