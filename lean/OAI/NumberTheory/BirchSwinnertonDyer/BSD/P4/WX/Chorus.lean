module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SunWeft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Stamped
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz.LegWP
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros

/-!
# At two legs and all precisions

Read the movement identities of `Stamped` in the real VP of the
original window. Use weave comparison to match the two sets of hard
Betti rows in a pair of legs in the zoomed window.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 SharedCat

variable {C : Context}

section
variable (W : WX C) (X Y : Primary) (s t : W.I) (c d : ℝ)

/-! ## The plucking operation -/

abbrev closeOp (a : W.α) : WOp (W.voice X s c a * 1) (W.voice X s c a) :=
  (WAtom.coeff _ _ X.obj.tensorUnitIso.hom.matrix).op

lemma works_close (h : W.b.Light) :
    W.station.Works .glob 0 (W.closeOp X s c) :=
  let a := WW.atom (.plus X) ()
  have v := W.voice_ok X s c h
  Station.Basic.geo (a * 1) a s (.const _ c) X.obj.tensorUnitIso.hom.geo (v.mul W.one_ok) v

variable (i : Y.obj.ι)

abbrev pluckInk : W.SunInk t (W.voice X s c * W.voice Y t d) (W.voice X s c) where
  op u a := (((W.barInk t Y (fun _ => d) i).op u a).left _).comp (W.closeOp X s c a)
  mat _ p g := X.pluck p (g t) Y i

open scoped Kronecker in
private lemma pluck_matrix (p : Nat.Primes) (g : GQ) :
    X.obj.tensorUnitIso.hom.matrix.castInt ℤ_[p] *
      ((1 : Matrix X.obj.ι X.obj.ι ℤ_[p]) ⊗ₖ Y.noteRow p g i) = X.pluck p g Y i := by
  ext j ⟨k,l⟩
  change (∑ x : X.obj.ι × Unit,
    ((if (j,()) = x then (1:ℤ) else (0:ℤ)) : ℤ) *
      ((1 : Matrix X.obj.ι X.obj.ι ℤ_[p]) x.1 k * Y.aria p g i l)) =
      if j = k then Y.aria p g i l else 0
  simp only [apply_ite ((↑) : ℤ → ℤ_[p]), Int.cast_one, Int.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, _root_.ite_true]
  simp [Matrix.one_apply]

lemma good_pluck (h : W.b.Light) :
    (W.pluckInk X Y s t c d i).Good := by
  have r := W.good_bar h t Y (.const _ d) i
  constructor
  · intro u
    simpa only [zero_add] using ((r.works u).left (W.voice_ok X s c h)).comp
      ((W.works_close X s c h).of_glob (Gate.wf_arch ..))
  · intro u
    funext a p g
    let m := congrArg (fun f => f a p g) (r.matrix u)
    unfold rune at m
    simp only [rune, WOp.mat_comp, WOp.mat_left, m]
    exact pluck_matrix X Y i p (g t)

end

variable {W : WX C} {N : W.α → ℝ}

/-! ## One leg -/

namespace Dance
variable (a : W.Dance)

abbrev instrument := a.L.wx.beadStep a.l a.x

abbrev song (X : Primary) (i : X.obj.ι) : a.L.wx.RayHom (a.D X) a.S :=
  a.instrument.pullReal (sluice C a.s a.n X i).sound

abbrev lyric (X : Primary) (i : X.obj.ι) : a.L.wx.RayHom a.S (a.D X) :=
  a.instrument.pullReal (current C a.s a.n X i).sound

lemma lyric_song (X : Primary) (i : X.obj.ι) :
    a.lyric X i ≫ a.song X i = 𝟙 _ := by
  have m := (sluice_chart C a.s a.n X).col_row i i
  rw [ite_eq_left rfl] at m
  exact congrArg a.instrument.pullReal m

open LegTwist

abbrev g0 : a.L.wx.Gem a.ps 1 (base a.L.wx.ref) a.S := a.r0

abbrev g (X : Primary) :
    a.L.wx.Gem a.ps (a.L.wx.voice X a.x a.c) (base a.L.wx.ref) (a.D X) :=
  a.r X

lemma radiant (h : W.Radiant N) : a.L.wx.Radiant N := ⟨h.light, h.nn, h.bound⟩

lemma shine (h : W.Radiant N) (X : Primary) (i : X.obj.ι) :
    Shine (W := a.L.wx) N (a.g X) a.g0 (a.L.wx.choir N a.ps X a.x a.c i) (a.song X i) :=
  (sluice C a.s a.n X i).shine (a.radiant h) a.x

end Dance

/-! ## Two legs -/

namespace Waltz

variable (w : W.Waltz)

abbrev scale := w.tx.obj w.a.S w.b.S
abbrev highL (X : Primary) := w.tx.obj (w.a.D X) w.b.S
abbrev highR (X : Primary) := w.tx.obj w.a.S (w.b.D X)
abbrev highJ (X Y : Primary) := w.tx.obj (w.a.D X) (w.b.D Y)

abbrev songL (X : Primary) (i : X.obj.ι) : W.RayHom (w.highL X) w.scale :=
  w.apart.tensorReal (w.a.song X i) (𝟙 _)

abbrev lyricL (X : Primary) (i : X.obj.ι) : W.RayHom w.scale (w.highL X) :=
  w.apart.tensorReal (w.a.lyric X i) (𝟙 _)

lemma lyric_song (X : Primary) (i) : w.lyricL X i ≫ w.songL X i = 𝟙 _ := by
  rw [lyricL, songL, w.apart.tensorReal_comp, Dance.lyric_song, Category.id_comp]
  exact w.apart.tensorReal_id

abbrev songR (X : Primary) (i : X.obj.ι) : W.RayHom (w.highR X) w.scale :=
  w.apart.tensorReal (𝟙 _) (w.b.song X i)

abbrev songJ (X Y : Primary) (i : Y.obj.ι) : W.RayHom (w.highJ X Y) (w.highL X) :=
  w.apart.tensorReal (𝟙 _) (w.b.song Y i)

abbrev wvL (X : Primary) := W.voice X w.a.y w.a.c
abbrev wvR (X : Primary) := W.voice X w.b.y w.b.c
abbrev wvJ (X Y) := w.wvL X * w.wvR Y

section

local notation "dd" => w.a.L.joinMap w.b.L (LegTwist.base w.a.L.wx.ref) (LegTwist.base w.b.L.wx.ref)

abbrev g0 : W.Gem w.ps 1 dd w.scale :=
  w.w0.inlay w.a.g0 w.b.g0

abbrev gL (X) : W.Gem w.ps (w.wvL X) dd (w.highL X) :=
  (w.wL X).inlay (w.a.g X) w.b.g0

abbrev gR (X) : W.Gem w.ps (w.wvR X) dd (w.highR X) :=
  (w.wR X).inlay w.a.g0 (w.b.g X)

abbrev gJ (X Y) : W.Gem w.ps (w.wvJ X Y) dd (w.highJ X Y) :=
  (w.wJ X Y).inlay (w.a.g X) (w.b.g Y)

variable (N)

abbrev playL (X : Primary) (i : X.obj.ι) :
    W.stone N w.ps (w.wvL X) ⟶ W.stone N w.ps 1 :=
  W.choir N w.ps X w.a.y w.a.c i

abbrev playR (X : Primary) (i : X.obj.ι) :
    W.stone N w.ps (w.wvR X) ⟶ W.stone N w.ps 1 :=
  W.choir N w.ps X w.b.y w.b.c i

abbrev playJ (X Y : Primary) (i : Y.obj.ι) :
    W.stone N w.ps (w.wvJ X Y) ⟶ W.stone N w.ps (w.wvL X) :=
  (W.pluckInk X Y w.a.y w.b.y w.a.c w.b.c i).arrow N w.ps

variable {N} (h : W.Radiant N)
include h

lemma horizonL : w.a.L.step.Horizon N N w.a.ps w.ps w.a.x :=
  w.a.L.step.bead_horizon (w.a.radiant h) h (fun _ => le_rfl) w.a.x w.a.s w.a.n
    (List.mem_singleton_self _) (by rw [ps_pair]; exact List.mem_cons_self)

lemma horizonR : w.b.L.step.Horizon N N w.b.ps w.ps w.b.x :=
  w.b.L.step.bead_horizon (w.b.radiant h) h (fun _ => le_rfl) w.b.x w.b.s w.b.n
    (List.mem_singleton_self _) (by rw [ps_pair]; exact List.mem_cons_of_mem _ List.mem_cons_self)

lemma exists_gnomon : Nonempty (W.Gnomon N w.ps w.b.y) := by
  obtain ⟨_, -, a⟩ := w.horizonR h
  exact ⟨⟨_,a⟩⟩

lemma shineL (X : Primary) (i : X.obj.ι) :
    Shine N (w.gL X) w.g0 (w.playL N X i) (w.songL X i) := by
  refine (w.wL X).shine N w.w0 ((w.wL X).sheen_ink N w.w0 (w.horizonL h)
    (w.a.L.wx.good_bar w.l w.a.x X (.const _ w.a.c) i)
    (W.good_bar w.l w.a.y X (.const _ w.a.c) i) ?_).1 (w.a.shine h X i) Shine.id
  intro a p g
  ext ⟨⟨⟩,⟨⟩⟩ ⟨j,⟨⟩⟩
  exact (mul_one _).symm

lemma shineR (X : Primary) (i : X.obj.ι) :
    Shine N (w.gR X) w.g0 (w.playR N X i) (w.songR X i) := by
  refine (w.wR X).shine N w.w0 ((w.wR X).swap.sheen_ink N w.w0.swap (w.horizonR h)
    (w.b.L.wx.good_bar w.l w.b.x X (.const _ w.b.c) i)
    (W.good_bar w.l w.b.y X (.const _ w.b.c) i) ?_).2 Shine.id (w.b.shine h X i)
  intro a p g
  ext ⟨⟨⟩,⟨⟩⟩ ⟨j,⟨⟩⟩
  exact (mul_one _).symm

lemma shineJ (X Y : Primary) (i : Y.obj.ι) :
    Shine N (w.gJ X Y) (w.gL X) (w.playJ N X Y i) (w.songJ X Y i) := by
  refine (w.wJ X Y).shine N (w.wL X) ((w.wJ X Y).swap.sheen_ink N (w.wL X).swap (w.horizonR h)
    (w.b.L.wx.good_bar w.l w.b.x Y (.const _ w.b.c) i)
    (W.good_pluck X Y w.a.y w.b.y w.a.c w.b.c i w.l) ?_).2 Shine.id (w.b.shine h Y i)
  intro a p g
  ext ⟨⟨⟩,j⟩ ⟨k,l⟩
  change (if j = l then Y.aria p (g w.b.y) i k else 0) =
    _ * (1 : Matrix X.obj.ι X.obj.ι ℤ_[p]) j l
  simp [Matrix.one_apply]

end

/-! ## Reprise at full resonance -/

abbrev reprise (W : WX C) : W.Reprise :=
  ⟨_, W.climb.r, W.zoom.b, W.climb.linLe, W.resonant.light⟩

abbrev rev : W.zoom.Waltz := w.pull (reprise W)

local notation "dd" =>
  w.rev.a.L.joinMap w.rev.b.L (LegTwist.base w.rev.a.L.wx.ref) (LegTwist.base w.rev.b.L.wx.ref)
local notation "N₀" => W.resonance

abbrev t0 : W.Treble dd w.rev.ps 1 w.scale := w.rev.g0

abbrev tL (X) : W.Treble dd w.rev.ps (w.rev.wvL X) (w.highL X) := w.rev.gL X

abbrev tR (X) : W.Treble dd w.rev.ps (w.rev.wvR X) (w.highR X) := w.rev.gR X

abbrev tJ (X Y) : W.Treble dd w.rev.ps (w.rev.wvJ X Y) (w.highJ X Y) := w.rev.gJ X Y

lemma glintL (X : Primary) (i : X.obj.ι) :
    Glint (w.tL X) w.t0 (w.rev.playL N₀ X i) (w.songL X i) :=
  w.rev.shineL W.resonant X i

lemma glintR (X : Primary) (i : X.obj.ι) :
    Glint (w.tR X) w.t0 (w.rev.playR N₀ X i) (w.songR X i) :=
  w.rev.shineR W.resonant X i

lemma glintJ (X Y : Primary) (i : Y.obj.ι) :
    Glint (w.tJ X Y) (w.tL X) (w.rev.playJ N₀ X Y i) (w.songJ X Y i) :=
  w.rev.shineJ W.resonant X Y i

variable {X : Primary}

abbrev revTicket (j : w.Ticket X) : w.rev.Ticket X :=
  w.pull_ticket (reprise W) j

abbrev hop (j : w.Ticket X) : W.RayHom (w.highL X) (w.highR X) :=
  W.toReal.map (w.moveVP j)

lemma revMove (j : w.Ticket X) :
    w.rev.moveVP (w.revTicket j) = (W.climb.pullG _).map (w.moveVP j) :=
  w.pull_move (reprise W) j

lemma glintMove (j : w.Ticket X) :
    Glint (w.tL X) (w.tR X) ((w.revTicket j).leap N₀) (w.hop j) := by
  apply Glint.pushed
  rw [← revMove]
  exact w.rev.moveVP_rel (w.revTicket j)

/-- Sign hop in scalar coordinates. -/
abbrev chime (k : w.Ticket .sign) : W.RayHom w.scale w.scale :=
  w.lyricL .sign () ≫ w.hop k ≫ w.songR .sign ()

lemma glintBell (k : w.Ticket .sign) :
    Glint w.t0 w.t0 ((w.revTicket k).bell N₀) (w.chime k) := by
  obtain ⟨g⟩ := w.rev.exists_gnomon W.resonant
  refine (w.glintL .sign ()).strip (w.lyric_song .sign ()) ?_
  rw [playL, (w.revTicket k).choir_bell g]
  exact (w.glintMove k).comp (w.glintR .sign ())

/-- Read the movement identity in real VP. -/
theorem hop_song (j : w.Ticket X) (k : w.Ticket .sign) (e : k.E = j.E) (i : X.obj.ι) :
    let a := w.hop j ≫ w.songR X i
    let b := w.songL X i
    let r := ∑ m, X.obj.conj i m • w.songL X m
    a + a = b + r + ((b - r) ≫ w.chime k) := by
  obtain ⟨g⟩ := w.rev.exists_gnomon W.resonant
  have a := (w.glintMove j).comp (w.glintR X i)
  have b := w.glintL X i
  have r := Glint.sum fun m => (w.glintL X m).zsmul (X.obj.conj i m)
  exact (a.add a).eq ((b.add r).add ((b.sub r).comp (w.glintBell k)))
    ((w.revTicket j).leap_choir (w.revTicket k) g e i)

variable (Y Z : Primary) (j : w.Ticket X) (f : X.obj.tensor Y.obj ⟶ Z.obj)

abbrev hopWP : W.RayHom (w.highJ X Y) (w.highR Z) :=
  W.toReal.map (w.wpVP X Y Z j f)

variable (N) in
lemma wLeap_wp :
    j.wLeap N Y Z f = (W.shPrec N).map (w.wp X Y Z j f) :=
  ((W.shPrec N).map_comp (j.move (w.backdrop Y)) (w.wpEval X Y Z f _)).symm

lemma revWP :
    w.rev.wpVP X Y Z (w.revTicket j) f = (W.climb.pullG _).map (w.wpVP X Y Z j f) :=
  Log.VP.Hom.ext fun i => Log.Proj.Hom.ext_matrix (w.pull_wp X Y Z (reprise W) j f i)

lemma glintWP :
    Glint (w.tJ X Y) (w.tR Z) ((w.revTicket j).wLeap N₀ Y Z f) (w.hopWP Y Z j f) := by
  rw [wLeap_wp]
  apply Glint.pushed
  rw [← revWP]
  exact RepBy.rel_send ..

/-- Polarized movement in real VP. -/
theorem hopWP_song (i : Z.obj.ι) :
    w.hopWP Y Z j f ≫ w.songR Z i =
      ∑ k : X.obj.ι × Y.obj.ι, f.matrix i k •
        (w.songJ X Y k.2 ≫ w.hop j ≫ w.songR X k.1) := by
  obtain ⟨g⟩ := w.rev.exists_gnomon W.resonant
  exact ((w.glintWP Y Z j f).comp (w.glintR Z i)).eq
    (.sum (fun k : X.obj.ι × Y.obj.ι =>
      ((w.glintJ X Y k.2).comp ((w.glintMove j).comp (w.glintR X k.1))).zsmul (f.matrix i k)))
    ((w.revTicket j).wLeap_choir Y Z f g (w.rev.playJ N₀ X Y) (fun _ a n =>
      ((W.zoom.good_pluck X Y _ _ _ _ n w.rev.l).certify a).stamp) i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Waltz
