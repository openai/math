module

public import OAI.Geometry.PlaneColoring.Book.AtlasProof.CoverageChecks
public import OAI.Geometry.PlaneColoring.Book.Place
public import OAI.Geometry.PlaneColoring.Book.View.Blockers

/-!
The opposite-corner Queen test. Suppose a corner reads complementary
live triples at its two neighbors. In a nondegenerate square they are
also neighbors of the opposite corner. Queen forces both these corner
positions to be crowns, with all four edges active. In particular, the
opposite corner is reached in the square record.
-/

namespace OAI.Geometry.PlaneColoring.Book.AtlasProof
open Pipes Sound

variable {H : Cover} {s : Score H}

private def Small (H : Cover) (x : ℂ) (p : Palette) : Prop :=
  (H.M x).card ≤ 4 ∧ H.Live x p

private lemma live_low [H.Good] [Sound] [Census s]
    (v : View s) (a : Ang) (m : Mask) (h : Low (v.pipe a) m) :
    Small H (v.x + dir a) (v.pal m) := by
  let g := (v.pipe a).g
  let n := g.inv.color m
  let w := v.next a h.1
  have he : w.pal n = v.pal m := by
    rw [v.pal_next]
    simp [View.pal, n, g, frame_color]
  rw [← he]
  change Small H w.x (w.pal n)
  have card := w.card
  rcases h.2 with ⟨ht,hn⟩ | ⟨ht,hn,hk⟩
  · change w.ty = 2 at ht
    change n = w.ty.pal at hn
    rw [hn,w.pal_ty]
    exact ⟨by rw [card,ht]; decide, w.t_live ht⟩
  · change w.ty = 3 at ht
    exact ⟨by rw [card,ht]; decide, (w.s_live ht n).mpr ⟨hn,hk⟩⟩

private lemma card_compl {p : Palette} (hc : p.card = 3) : pᶜ.card = 3 := by
  rw [Finset.card_compl,hc]; decide

private lemma crowned [H.CrossingCrown] (s : Score H) (z : Place) (i : Ix)
    {p : Palette}
    (hne : z.dir i false ≠ z.dir i true)
    (hopp : z.dir i false + 3 ≠ z.dir i true)
    (hc : p.card = 3)
    (ha : Small H (z.pos (otherIx i false)) p)
    (hb : Small H (z.pos (otherIx i true)) pᶜ) :
    H.Crown (z.pos i) ∧
      s.active (z.pos i) (z.dir i false) ∧ s.active (z.pos i) (z.dir i true) := by
  rw [Place.pos_other] at ha hb
  obtain ⟨hx,xf⟩ := Cover.CrossingCrown.crossing_is_crowned s hne hopp hc ha.1 hb.1 ha.2 hb.2
  have hopp' : z.dir i true + 3 ≠ z.dir i false := by
    intro h
    exact hopp (by rw [← h, add_three_add_three])
  obtain ⟨_,xt⟩ := Cover.CrossingCrown.crossing_is_crowned s hne.symm hopp' (card_compl hc)
    hb.1 ha.1 hb.2 (by rw [compl_compl]; exact ha.2)
  exact ⟨hx,xf,xt⟩

private lemma diagonal_other (i : Ix) (j : Bool) :
    otherIx (diagonal i) j = otherIx i (!j) := by
  revert i j; decide

private lemma diagonal_dir (z : Place) (i : Ix) (j : Bool) :
    z.dir (diagonal i) j = z.dir i j + 3 := by
  rw [← otherIx_otherIx (diagonal i) j, Place.dir_other, diagonal_other]
  cases j
  · exact congrArg (· + 3) (z.dir_parallel i true)
  · exact congrArg (· + 3) (z.dir_parallel i false)

variable [Sound] [Census s] {z : Place} {sq : Square}

omit [Sound] in
private lemma read_on (m : Match s z sq) (i : Ix) (hi : (sq.corner i).reached)
    (j : Bool) (h : s.active (z.pos i) (z.dir i j)) :
    ((sq.corner i).pipe j).on := by
  rw [← m.pipe i hi, View.pipe_on, m.x]
  exact h

private lemma read_crown (m : Match s z sq) (i : Ix) (hi : (sq.corner i).reached)
    (h : H.Crown (z.pos i)) :
    (sq.corner i).ty.crown := by
  rw [← m.ty i hi, View.crown, m.x]
  exact h

omit [Sound] in
private lemma reach_back (m : Match s z sq) (i : Ix) (j : Bool)
    (hr : (sq.corner (otherIx i j)).reached)
    (h : s.active (z.pos i) (z.dir i j)) :
    (sq.corner i).reached := by
  rw [← otherIx_otherIx i j]
  apply m.reach hr
  apply read_on m _ hr
  rw [Place.pos_other, Place.dir_other, Score.active_opposite]
  exact h

public lemma no_clash [H.Good] [H.CrossingCrown] (m : Match s z sq)
    (i : Ix) (mask : Mask) :
    ¬ Clash sq i mask := by
  rintro ⟨hi,h0,h6,hc,ha,hb,h⟩
  let v := m.view i hi
  let p := v.pal mask
  have hp : p.card = 3 := by rw [v.pal_card, hc]; rfl
  have hne : z.dir i false ≠ z.dir i true := by
    rw [← m.gap_view i hi] at h0
    exact Ne.symm (mt (v.gap_eq_zero ..).mpr h0)
  have hopp : z.dir i false + 3 ≠ z.dir i true := by
    rw [← m.gap_view i hi] at h6
    exact Ne.symm (mt (v.gap_eq_six ..).mpr h6)
  rw [← m.pipe i hi] at ha hb
  have pa : Small H (z.pos (otherIx i false)) p := by
    rw [Place.pos_other, ← m.x i hi]
    exact live_low v _ _ ha
  have pb : Small H (z.pos (otherIx i true)) pᶜ := by
    rw [Place.pos_other, ← m.x i hi, ← v.pal_not]
    exact live_low v _ _ hb
  obtain ⟨hx,_,xt⟩ := crowned s z i hne hopp hp pa pb
  have hne' : z.dir (diagonal i) false ≠ z.dir (diagonal i) true := by
    rw [diagonal_dir, diagonal_dir]
    exact fun e => hne (add_right_cancel e)
  have hopp' : z.dir (diagonal i) false + 3 ≠ z.dir (diagonal i) true := by
    rw [diagonal_dir, diagonal_dir]
    exact fun e => hopp (add_right_cancel e)
  obtain ⟨hy,yf,yt⟩ := crowned s z (diagonal i) hne' hopp' (card_compl hp)
    (by rw [diagonal_other]; exact pb)
    (by rw [diagonal_other, compl_compl]; exact pa)
  have hr := reach_back m _ false
    (by rw [diagonal_other]; exact m.reach hi (read_on m i hi true xt)) yf
  exact h ⟨read_crown m _ hi hx, hr, read_crown m _ hr hy,
    read_on m _ hr false yf, read_on m _ hr true yt⟩

end OAI.Geometry.PlaneColoring.Book.AtlasProof
