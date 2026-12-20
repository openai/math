module

public import OAI.NumberTheory.BSD.C04.Cells.Defs

public section

namespace OAI.NumberTheory.BSD.C02.Hub

open Filter Matrix ShaFiniteness HeckeWeil.AR RankCircuits

class CellAPI : Prop where
  len_cell {C s K} (H : Hub C s K) (X) {w} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.m ≤ w) :
    len (H.cell X w B c) = X.mass K B c
  cost_cell {C s K} (H : Hub C s K) (X) {w} {B : Box} {c : Tint}
      (hc : c.F ≤ K) (hw : B.m ≤ w) :
    H.cost (H.cell X w B c) ≤
      ↑(X.mass K B c * B.band.avg * (w + B.tax C c.F) : ℝ)
  send_slot_le {C s K} (H : Hub C s K) (X w) {B} {c : Tint}
      (hc : c.F ≤ K) {v : K.Pl} {d k} (he : Enough v.1 k B d) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) ≤
      H.spec v d (H.cell X w B c)
  send_slot_eq {C s K} (H : Hub C s K) (X) {w B} {c : Tint}
      (hc : c.F ≤ K) {v : K.Pl} {d k} (he : Enough v.1 k B d)
      (ha : B.h * logp v.1 ≤ w) :
    (H.send v d k X w).map (H.slot v d k X B (c.colors hc)) =
      H.spec v d (H.cell X w B c)
  cell_mono' {C s K} (H : Hub C s K) (X w) {B B' : Box} {c c' : Tint}
      (hc : c.F ≤ K) (hc' : c'.F ≤ K)
      (hb : B ≤ B') (h : c.colors hc ⊆ c'.colors hc') :
    H.cell X w B c ≤ H.cell X w B' c'
  cell_mono {C s K} (H : Hub C s K) (X w) {B B' : Box} {c : Tint}
      (hc : c.F ≤ K) (hb : B ≤ B') :
    H.cell X w B c ≤ H.cell X w B' c
  rad_cell {C s K} (H : Hub C s K) (X) {w w' : ℝ} (p) (B) {c : Tint}
      (hc : c.F ≤ K) (hw : w' ≤ w) :
    (H.rad X w w' p).map (H.cell X w B c) = H.cell X w' B c
  cell_split {C s K} (H : Hub C s K) (X w B) {c : Tint} {F}
      (hc : c.F ≤ F) (hF : F ≤ K) :
    H.cell X w B c = ⨆ g ∈ c.colors hc, H.cell X w B ⟨F, g⟩
  cell_parts {C s K} (H : Hub C s K) (X w) {B : Box} {c : Tint}
      (hc : c.F ≤ K) {t} (ht : Band.Parts t B.band.lo B.band.hi) :
    H.cell X w B c = ⨆ I ∈ t, H.cell X w ⟨I, B.h, B.pos⟩ c

  cell_indep {C s K} (H : Hub C s K) (X) {F : NF} {w}
      {ι : Type} [Fintype ι] (B : ι → Box) (g : ι → F.Gal)
      (hF : F ≤ K) (ha : Pairwise fun i j => g i = g j → (B i).Apart (B j))
      (hw : ∑ i, (B i).m ≤ w * F.deg) :
    iSupIndep (fun i => H.cell X w (B i) ⟨F, g i⟩)
  color_indep {C s K} (H : Hub C s K) (X) {F} {w} {B : Box}
      (hF : F ≤ K) (hw : B.m ≤ w) :
    iSupIndep (fun g => H.cell X w B ⟨F, g⟩)
  len_box {C s K} (H : Hub C s K) (X) {w} {B : Box} (hw : B.m ≤ w) :
    len (H.box X w B) = X.vol K * B.m
  box_split {C s K} (H : Hub C s K) (X w B) {F} (hF : F ≤ K) :
    H.box X w B = ⨆ g : F.Gal, H.cell X w B ⟨F, g⟩
  cell_le_box {C s K} (H : Hub C s K) (X w B) {c : Tint} (hc : c.F ≤ K) :
    H.cell X w B c ≤ H.box X w B
  box_mono {C s K} (H : Hub C s K) (X w) {B B' : Box} (hb : B ≤ B') :
    H.box X w B ≤ H.box X w B'
  box_indep {C s K} (H : Hub C s K) (X) {w}
      {ι : Type} [Fintype ι] (B : ι → Box)
      (ha : Pairwise fun i j => (B i).Apart (B j))
      (hw : ∑ i, (B i).m ≤ w) :
    iSupIndep (fun i => H.box X w (B i))

  send_box_le {C s K} (H : Hub C s K) (X w) {B} {F} (hF : F ≤ K)
      {v : K.Pl} (hu : Unram F v.1) {d k} (he : Enough v.1 k B d) :
    (H.send v d k X w).map (H.slot v d k X B Finset.univ) ≤
      H.spec v d (H.box X w B)
  send_box_eq {C s K} (H : Hub C s K) (X) {w B} {F} (hF : F ≤ K)
      {v : K.Pl} (hu : Unram F v.1) {d k} (he : Enough v.1 k B d)
      (ha : B.h * logp v.1 ≤ w) :
    (H.send v d k X w).map (H.slot v d k X B Finset.univ) =
      H.spec v d (H.box X w B)
  spec_box_split {C s K} (H : Hub C s K) (X) {w} {B : Box} {F} (hF : F ≤ K)
      {v : K.Pl} (hu : Unram F v.1) (ha : B.h * logp v.1 ≤ w) (d) :
    H.spec v d (H.box X w B) = ⨆ g : F.Gal, H.spec v d (H.cell X w B ⟨F, g⟩)
  spec_color_indep {C s K} (H : Hub C s K) (X) {w} {B : Box} {F} (hF : F ≤ K)
      {v : K.Pl} (hu : Unram F v.1) (ha : B.h * logp v.1 ≤ w) (d) :
    iSupIndep (fun g => H.spec v d (H.cell X w B ⟨F, g⟩))
  spec_period {C s K} (H : Hub C s K) (X) {w} {F} (hF : F ≤ K)
      {v : K.Pl} (hu : Unram F v.1) (d) {x h : ℝ} {t}
      (ht : Band.Parts t x (x + logp v.1)) (hh : 0 < h) (hw : h * logp v.1 = w) :
    (⨆ I ∈ t, H.spec v d (H.box X w ⟨I, h, hh⟩)) = ⊤ ∧
      iSupIndep (fun I : t => H.spec v d (H.box X w ⟨I, h, hh⟩))

  rad_kernel_bound {C s K} (H : Hub C s K) (X) {B : Box} {w} (hw : B.m ≤ w)
      (q : Nat.Primes) (hu : Unram K q) :
    ∃ b : ℝ, ∀ W : ℝ, w ≤ W → B.h * logp q ≤ W →
      ∀ v : K.Pl, v.1 ≠ q → ∀ d,
        len (H.spec v d (H.box X W B) ⊓ (H.radL v d X W w q).ker) ≤ b

export CellAPI (
  len_cell cost_cell send_slot_le send_slot_eq cell_mono' cell_mono rad_cell cell_split
  cell_parts cell_indep color_indep len_box box_split cell_le_box box_mono box_indep
  send_box_le send_box_eq spec_box_split spec_color_indep spec_period rad_kernel_bound)

end OAI.NumberTheory.BSD.C02.Hub
