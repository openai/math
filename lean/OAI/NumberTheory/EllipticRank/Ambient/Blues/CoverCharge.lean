module
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.Jazz
public import OAI.NumberTheory.EllipticRank.Ambient.Blues.FullHouse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square Gate Gems FQ
set_option synthInstance.maxSize 4096

open NSA HX Growth ScaleSeq
open scoped Performance
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi
namespace Run
variable (z : Run)

open Filter HX.Obj
variable [PrismAPI] [z.toPlayhouse.OffBook]
variable {s t : Slot} {x y : ℝˢ} {A : z.Col}

variable [z.Starry] [Spectrum.WAPI]

/-- Pair mask. `mem_duet`: evaluations related by branch action. -/
abbrev duetMask (s : Slot) (x y : ℝˢ) (A : z.Col) : (z.V x ×ₕ z.V y).Sub :=
  ((z.ev s x).prod (z.ev s y)).preimage (z.br s A).graph

lemma mem_duet {a : (z.V x).El ⊤} {b : (z.V y).El ⊤} :
    a.pair b ∈ₕ z.duetMask s x y A ↔ z.br s A (z.ev s x a) = z.ev s y b := by
  simp [duetMask]

variable (hs : z.Lamp s) (hx : z.cfg.Strip x) (hy : z.cfg.Strip y) (ha : z.Handy A)
include hs hx hy ha

/-- Playback implies we hit the mask. -/
lemma sold_one {a : (z.V x).El ⊤} {c : (z.V y).El ⊤}
    (play : ∀ᶠ b : z.Bench in atTop, b.mark s c = b.tint s A (b.mark s a)) :
    z.br s A (z.ev s x a) = z.ev s y c := by
  apply z.marked_ext hs
  filter_upwards [play,z.ev_mark hs hx a,z.ev_mark hs hy c,z.br_mark hs ha (z.ev s x a)]
    with b e x y t
  rw [t,x,y,e]

/-- Pair relation realizes the mask (sufficient output width). -/
lemma sold_duet (le : s.mu ≤ y) :
    z.ribbon s x y A = z.duetMask s x y A := by
  refine sold_out (sample := fun _ => True) trivial
    (fun U all => top_unique (Sub.le_iff.mpr (fun _ _ => all _ trivial))) ?_ ?_
  · exact fun _ m => z.mem_duet.mpr (z.sold_one hs hx hy ha (z.ribbon_play hs hx hy ha m))
  · apply mask_fee _ (z.ev_epi hs hy le) _ (z.ribbon_dim hs hx hy ha)
    ext; rw [Sub.mem_vert,z.mem_duet,Hom.mem_ker,Hom.apply_zero,Hom.apply_zero,eq_comm]

omit hs hx ha in
lemma duet_widen {w} (hs : z.Lamp s) (hw : z.cfg.Strip w) (le : y ≤ w) :
    (z.duetMask s x y A).zone ≤ (z.duetMask s x w A).zone := by
  let R := z.duetMask s x y A
  have step {v : (z.V x ×ₕ z.V y).El ⊤} (m : v ∈ₕ R) :
      (z.note v.fst).pair (z.note v.snd) ∈ₕ (z.duetMask s x w A).zone := by
    rw [←z.louder_note hy hw le v.snd, ←z.pair_sub,z.mem_duet,
      z.ev_louder hy hw le hs, ←z.mem_duet,El.eta]
    exact m
  rw [Zone.le_iff]
  intro p m
  have h := step (v := (z.V x ×ₕ z.V y).view p (R.hi m)) (Sub.view_mem.mpr m)
  rw [←Pin.eta (z := p)]
  exact h

lemma mm_guard (p : Printing z.sheets) :
    (z.club p).MM s x y A ≤ z.pairzone s x (max y s.mu) A := by
  have hw : z.cfg.Strip (max y s.mu) :=
    ⟨hy.1.trans (le_max_left ..), max_le hy.2 hs.mu.2⟩
  rw [←z.ribbon_zone hs hx hw ha, z.sold_duet hs hx hw ha (le_max_right ..)]
  exact z.duet_widen hy hs hw (le_max_left ..)
