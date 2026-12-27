module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Layout.Picture
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Project.Red

/-! Packaging a layout into windows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology
namespace BSDSpec.Timepiece.Reed

namespace Project.Layout

open _root_.CategoryTheory CategoryTheory Limits BSD Common.Hodge SharedCat P3 Jump Marker
open scoped Classical

variable {p : Nat.Primes} {C : Type 1} [SmallCategory C] [Abelian C]
  [Length C] [Length.Complete C] {M : Type} {L : Levels}
  {W : Windows p (len : C → ℝ) L} {τ : Tuning} {S : Stack (Cp p) M W}

variable (P : Layout τ S)

lemma laws (i) : (P.ops i).Laws (fun c => ‖c‖ = 1) := by
  apply Stereo.pack_laws (fun m => S.stereo i (P.κ m))
  · intro m
    rw [← show S.pitch (P.κ m) = (m : Pitch) from Pitch.ext (P.width m)]
    exact P.tuned.laws.stereo_laws ..
  · intro m n ne b b' c c' J J'
    exact P.tuned.laws.elementary.commute i (P.κ m) (P.κ n) b b' (.taylor J c) (.taylor J' c')
      (P.injective.ne ne)

def data (i) := P.pattern i (P.tube i)

omit [Length.Complete C] in
lemma width_eq (u : Ori) : S.width (P.κ u.marker) = u.aperture :=
  P.width u.marker

omit [Length.Complete C] in
lemma in_width {u : Ori} {J} (h : J ≤ u.span) : In (S.width (P.κ u.marker)) J := by
  rw [P.width_eq u]; exact h

omit [Length.Complete C] in
lemma head (u : Ori) (s) : left (S.width (P.κ u.marker)) s = u.head s := by
  rw [P.width_eq u]; rfl

lemma jet_eq (i) (u : Ori) (c s) :
    (P.data i).jet u c s = S.keys.jet i (P.κ u.marker) u.rev c s :=
  congrArg (fun J => kernelSubobject (End.coeHom (S.keys.op i (P.κ u.marker) u.rev (.taylor J c))))
    (P.head u s).symm

lemma freq (i) (u : Ori) {J} (h : J ≤ u.span) :
    (P.data i).freq u J = S.keys.H i (P.κ u.marker) u.rev J :=
  (P.tuned.laws.elementary.frequency i _ u.rev J (P.in_width h)).2.1

def window (i : L.Index) : Window p C where
  toWindowData := P.data i
  D_nonneg := i.dur_zero_le
  wt_nonneg := P.wt_nonneg i
  len_V := (W.length i).trans (mul_comm ..)
  u_atTop := τ.large
  u_dvd := τ.dvd
  tail_anti := W.tail_anti i
  size_tail d := (W.size_tail i d).trans (mul_comm ..)
  tail_zero := W.tail_zero i
  tail_D := W.tail_dur i
  laws := P.laws i
  repl_tail u c J d := P.tuned.laws.tail_stable i (P.κ u.marker) u.rev (.taylor J c) d
  repl_cont u c J := P.tuned.laws.repl_cont i (P.κ u.marker) u.rev c J
  size_freq u {J} h := by
    have eq := P.tuned.laws.elementary.size i _ u.rev J (P.in_width h)
    rw [P.tuned.laws.elementary.width, P.width_eq] at eq
    exact (congrArg size (P.freq i u h)).trans (eq.trans (mul_comm ..))
  crt u c d hc sep hd hs x hx hk :=
    P.tuned.laws.crt i (P.κ u.marker) u.rev c d hc sep hd (hs.trans (P.width_eq u).ge) x
      (by rw [P.head]; exact FM.mem_of_le (P.freq i u (u.head_le _)).le hx)
      (fun j => FM.mem_of_le (P.jet_eq i u ..).le (hk j))
  depth_match u A B c v R ha h0 hb hv hc hr sa sb x y hx hy ht :=
    P.tuned.laws.depth_match i (P.κ u.marker) u.rev A B c v R
      (P.in_width ha) h0 (P.in_width hb) hv hc hr sa sb x y
      (FM.mem_of_le (P.freq i u ha).le hx) (FM.mem_of_le (P.freq i u hb).le hy)
      (FM.mem_of_le (P.jet_eq i u ..).le ht)
  tube_mono _ _ _ h := P.tube_mono h
  tube_finite _ Q := P.tube_finite i _ Q
  tube_empty _ := P.tube_empty i _
  tube_extend _ hb e he Q := P.tube_extend hb e he Q
  tube_unit ha d := P.tube_unit ha d
  tube_lower ha j c hc s := (P.tube_lower ha j c hc s).trans (P.jet_eq i _ c s).symm
  tube_upper {_} _ {a} ha j s := (P.tube_upper ha j s).trans (P.jet_eq i (a j).flip _ _).symm
  repl_tube _ Q := P.repl_tube i _ Q
  le_size_pic ha X := P.le_size_pic ha X
  size_pic ha _ h := P.size_pic ha h
  pic_split ha _ _ _ hx h := P.pic_split ha h hx
  pic_levels ha _ _ c := P.pic_levels ha c

lemma fits_proof (i) : P.Fits i := by
  refine ⟨P.tube i, P.window i, rfl, ?_⟩
  rcases i.m.eq_zero_or_pos with h|h
  · rw [h]
    exact ⟨Window.companionZero (by rw [← h]; exact killed W i)⟩
  refine ⟨{
    lo := P.window (thin i)
    d_eq := rfl
    killed := killed W i
    red := W.lower (thin_le h)
    tail_red := tail_red W h
    tail_exact := tail_exact W h
    repl_red u c J :=
      P.tuned.laws.elementary.lower (thin_le h) (P.κ u.marker) u.rev (.taylor J c)
    tube_red _ Q := P.tube_lowering (thin_le h) _ Q
  }⟩

end Project.Layout
end BSDSpec.Timepiece.Reed

end OAI.NumberTheory.BirchSwinnertonDyer
