module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LocalDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slice.Red
import OAI.NumberTheory.BSD.RADCOM.Cat.Endpt.Align
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TArr
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Basic

/-!
# Local endpoint comparison: gap identity

For two local matches and two local arrows induced by a common
ambient arrow, the maps have equal effect on arbitrary specialized
cuts: namely, clock each on the gap between the image (of the
specialization of one generic cut) and the specialization of another
generic cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
open Sheet Coh Filter Topology

/-- Local arrows compare via the ambient slice pair and change of labels. -/
def Square {W : Coh} (v : W.Place) (d : ℝ) (x y : W.C.Slice) (e : W.C.Arr)
    (x' y' : W.C.Slice) (e' f g : W.C.Arr) : Prop :=
  ∃ r k, (v.redSlice d x).Over (v.redSlice d x') r k ∧
    (v.redSlice d y).Over (v.redSlice d y') r g ∧
    k ⊚ v.redArr d e = v.redArr d e' ⊚ f

section
variable {C : Sheet} (q : C.Charge)

private theorem over_gap {s t : C.Slice} {r k} (h : s.Over t r k) (X Y : C.Cut) :
    q.gap (k.map X) Y = q.gap (r.map (s.pull X)) (t.pull Y) := by
  rw [h.map_eq_push]
  exact h.tgt.charge_gap_push q ((r.map_mono (s.pull_le_hi X)).trans h.span.hi) _

private theorem square_gap {f g e e' : C.Arr} {X Y : C.Cut}
    (t : f.tgt = e'.src)
    (sq : g ⊚ e = e' ⊚ f) (m : e'.Mono)
    (hf : q.Strict f.tgt.full) (le : Y ≤ f.tgt.full) :
    q.gap (f.map X) Y = q.gap (g.map (e.map X)) (e'.map Y) := by
  rw [← Arr.map_comp, sq, Arr.map_comp]
  symm
  exact q.loc.gap_map_map m (hf.of_le (f.map_le_full _)) (t ▸ f.map_le_full _) (t ▸ le)

private theorem diff_gap (r : C.Arr) {X Y X' Y' : C.Cut}
    (hx : q.Strict X) (hy : q.Strict Y) (hx' : q.Strict X') (hy' : q.Strict Y') :
    |q.gap (r.map X) X' - q.gap (r.map Y) Y'| ≤ q.d1 X Y + q.d1 X' Y' := by
  rw [← q.loc_gap, ← q.loc_gap, ← q.loc_d1, ← q.loc_d1]
  have le {X Y X' Y'} (hx : q.Strict X) (hy : q.Strict Y)
      (hx' : q.Strict X') (hy' : q.Strict Y') :
      q.loc.gap (r.map X) X' - q.loc.gap (r.map Y) Y' ≤ q.loc.d1 X Y + q.loc.d1 X' Y' := by
    rw [q.loc.d1_comm X']
    linarith only [q.loc.gap_triangle (hx.map r) (hy.map r) X',
      q.loc.gap_triangle (hy.map r) hy' X', q.loc.gap_map_le r hx Y,
      q.loc.gap_le_d1 X hy, q.loc.gap_le_d1 Y' hx']
  rw [abs_sub_le_iff]
  exact ⟨le hx hy hx' hy', by rw [q.loc.d1_comm X,q.loc.d1_comm X']; exact le hy hx hy' hx'⟩

end

variable {W : Coh} [W.Strict] {v : W.Place} {d : ℝ}

private theorem Square.bound (hd : 0 ≤ d)
    {A B : W.C.Ob} {x y : W.C.Slice} {e : W.C.Arr} {X Y : W.G.Cut}
    {A' B' : W.C.Ob} {x' y' : W.C.Slice} {e' : W.C.Arr} {X' Y' : W.G.Cut}
    {f g : W.C.Arr}
    (sq : Square v d x y e x' y' e' f g)
    (hf : f :ₒ v.red d A ⟶ v.red d A')
    (hx : W.Sat x) (hy : W.Sat y) (host : x.host = y.host)
    (src : B = y.obj)
    (he : e :ₒ A ⟶ x.obj) (me : (v.redArr d e).Iso)
    (hx' : W.Sat x') (hy' : W.Sat y') (host' : x'.host = y'.host)
    (src' : B' = y'.obj)
    (he' : e' :ₒ A' ⟶ x'.obj) (me' : (v.redArr d e').Iso)
    (hX : v.Dom A X) (hY : v.Dom B Y) (hX' : v.Dom A' X') (hY' : v.Dom B' Y') :
    |W.charge.gap (f.map (v.spec d A X)) (v.spec d A' X') -
     W.charge.gap (g.map (v.spec d B Y)) (v.spec d B' Y')| ≤
      v.weight * d *
        (dist ((W.η.slice x).pull ((W.η.arr e).map X)) ((W.η.slice y).pull Y) +
         dist ((W.η.slice x').pull ((W.η.arr e').map X')) ((W.η.slice y').pull Y')) := by
  subst B B'
  obtain ⟨r,k,tx,ty,s⟩ := sq
  rw [square_gap W.charge (hf.tgt.trans (v.redArr_on d he').src.symm) s me'.mono
    (hf.tgt ▸ (v.tor_red hd _).strict) (hf.tgt ▸ hX'.spec_le hd)]
  rw [← hX.spec_map_of_mono hd hx.obj he me.mono, ← hX'.spec_map_of_mono hd hx'.obj he' me'.mono]
  rw [over_gap W.charge tx, over_gap W.charge ty,
    ← hx.spec_pull hd (hX.map hx.obj he), ← hy.spec_pull hd hY,
    ← hx'.spec_pull hd (hX'.map hx'.obj he'), ← hy'.spec_pull hd hY']
  have u := hx.dom_pull (hX.map hx.obj he)
  have t := hy.dom_pull hY
  have u' := hx'.dom_pull (hX'.map hx'.obj he')
  have t' := hy'.dom_pull hY'
  rw [host] at u ⊢
  rw [host'] at u' ⊢
  have strict {A X} (a : v.Dom A X) := (v.tor_red hd _).strict.of_le (a.spec_le hd)
  rw [mul_add]
  exact (diff_gap W.charge r (strict u) (strict t) (strict u') (strict t')).trans
    (add_le_add (u.d1_spec_le hd t) (u'.d1_spec_le hd t'))

variable [UPTheory] {ι : Type*} [Small.{1} ι] {U : Ultrafilter ι}
variable {D : Coh} {L : Ultra U (fun _ => W) D}
variable {a b a' b' : L.BLink}
  {x y x' y' : ι → W.C.Slice} {e e' : ι → W.C.Arr} {l l' : L.g.UPLink}
variable {w : D.Place}

omit [W.Strict] in
theorem eta (h : LocalMatch v d a b x y e l) : D.η.ob a.tgt = D.η.ob b.tgt :=
  h.pass.on.tgt.trans (h.align.eq.trans b.eta_tgt.symm)

omit [W.Strict] in
private theorem close (h : LocalMatch v d a b x y e l)
    {X Y Z} (ha : a.g.Cut X Z) (hb : b.g.Cut Y Z) :
    Tendsto (fun i => dist
      ((W.η.slice (x i)).pull ((W.η.arr (e i)).map (X i)))
      ((W.η.slice (y i)).pull (Y i))) U (𝓝 0) := by
  have p := h.pass.map ha
  rw [Ob.map_id, inf_eq_left.mpr (a.host_tgt ha).le] at p
  exact h.align.close p hb

variable [L.FractionLaws] [L.CutLaws] [L.ArrowLaws]

omit [W.Strict] [L.ArrowLaws] in
private theorem gap_limit {t : L.TLink} {X Y X' Y'}
    (h : t.Cut X X') (k : t.Cut Y Y') :
    Tendsto (fun i => W.charge.gap (X i) (Y i)) U (𝓝 (D.charge.gap X' Y')) :=
  h.charge.sub (h.inf k).charge

theorem gap
    (h : LocalMatch v d a b x y e l) (h' : LocalMatch v d a' b' x' y' e' l')
    (p : L.Specializes (fun _ => v) w) (hd : 0 ≤ d)
    {f g} {F G} (hf : (p.red hd a).Arr (p.red hd a') f F)
    (hg : (p.red hd b).Arr (p.red hd b') g G)
    (sq : ∀ᶠ i in U, Square v d (x i) (y i) (e i) (x' i) (y' i) (e' i) (f i) (g i))
    {Z Z'} (hz : Z ≤ (D.η.ob a.tgt).full) (hz' : Z' ≤ (D.η.ob a'.tgt).full) :
    D.charge.gap (F.map (w.spec d a.tgt Z)) (w.spec d a'.tgt Z') =
      D.charge.gap (G.map (w.spec d b.tgt Z)) (w.spec d b'.tgt Z') := by
  obtain ⟨X,hX⟩ := a.cut_surj ⟨a.bundle_tgt,hz⟩
  obtain ⟨Y,hY⟩ := b.cut_surj ⟨b.bundle_tgt,h.eta ▸ hz⟩
  obtain ⟨X',hX'⟩ := a'.cut_surj ⟨a'.bundle_tgt,hz'⟩
  obtain ⟨Y',hY'⟩ := b'.cut_surj ⟨b'.bundle_tgt,h'.eta ▸ hz'⟩
  have left := gap_limit (hf.map (p.spec hd _ hX)) (p.spec hd _ hX')
  have right := gap_limit (hg.map (p.spec hd _ hY)) (p.spec hd _ hY')
  have zero := ((h.close hX hY).add (h'.close hX' hY')).const_mul (v.weight * d)
  rw [add_zero,mul_zero] at zero
  refine sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto (left.sub right).abs zero ?_))
  filter_upwards [sq, p.left, hf.host, h.sat_x, h.sat_y, h.host, h.src, h.on, h.iso,
    h'.sat_x, h'.sat_y, h'.host, h'.src, h'.on, h'.iso, a.host_src hX, b.host_src hY,
    a'.host_src hX', b'.host_src hY']
    with i sq ext f x y r s e m x' y' r' s' e' m' hx hy hx' hy'
  exact sq.bound hd f x y r s e m x' y' r' s' e' m'
    (ext.dom hx) (ext.dom hy) (ext.dom hx') (ext.dom hy')

end OAI.NumberTheory.BSD.RADCOM.Renew.LocalMatch
