module
public import OAI.NumberTheory.EllipticRank.Bisq.Digest.Cast

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable [z.Ukulele] [z.Paver] [z.PaverOK]
variable {E : EC.Env}

namespace Relay
variable [s : Smelt z]

theorem hum {v w : OnEar z.E z.Ink} {p}
    (eq : s.horn.twist p (s.pad.dab v) = s.pad.dab w) :
    z.Hum (fun i => v (hitEar p i)) w := by
  have zero : (ravg fun i => (z.pigment (v (hitEar p i))).d (z.pigment (w i)) ^ 2) = 0 := by
    have h : (s.pad.dab (bend p v)).d (s.pad.dab w) ^ 2 = 0 := by rw [s.twist,eq]; simp
    rw [Pad.d] at h
    simp only [bend_eval] at h
    exact h
  unfold Hum
  rw [zero]
  rtrop

theorem songbook : Nonempty z.Songbook := by
  obtain ⟨catalog,size,capture,br⟩ :=
    tiers.capture (X := HPerm (Packet z.E)) (by brief)
  exact ⟨{
    catalog, size, capture
    budget := song
    includes := tiers.le
    scale := tiers.scale
    brief := br
    ray := fun h b x y => hum (by
      rw [ray_dab y,ray_dab x]
      exact (s.glossy.sings.rays h b x y).1)
    back := fun h b x y => hum (by
      rw [back_dab y,back_dab x]
      exact (s.glossy.sings.rays h b x y).2)
    mt := fun t _ h b => hum (by rw [mt_dab]; exact s.glossy.sings.mt t h b)
    shadow := fun m t _ h b => hum (by rw [shade_dab]; exact s.glossy.sings.shade m t h b)
  }⟩

theorem printer_ok : z.PrinterOK where
  book := songbook
  ray_nested h x y := by
    rw [ray_pot x,ray_pot y]
    exact s.glossy.rays.nested h x y
  ray_joint h x y := by
    rw [ray_pot x,ray_pot y,ray_pot (by brief),s.glossy.rays.joint h x y]
  ray_opposite h j x y := by
    rw [ray_pot x,back_pot y,s.glossy.rays.opposite h j x y]
  ray_nil := by rw [ray_pot (by brief)]; exact s.glossy.rays.ray_nil
  ray_ray_nonneg X Y x y := by
    rw [ray_pot x,ray_pot y]
    rtrop only [s.glossy.rays.ray_ray X Y x y]
  seed_eq := plays_mt.add (plays_ray (by brief)) plays_seed fun _ => rfl
  mt_ray_nonneg X x := by
    obtain ⟨c,_,l,_⟩ := plays_mt.pair_trap (plays_ray x)
    rtrop only [l,s.glossy.rays.mt_ray X x (ifst c)]
  seed_back_nonneg h f x := by
    obtain ⟨c,_,l,_⟩ := plays_seed.pair_trap (plays_back x)
    rtrop only [l,s.glossy.rays.seed_back h f x (ifst c)]
  shadowMT_ray {_ _ m} h x := by
    obtain ⟨c,c',l,u⟩ := (plays_shade m).pair_trap (plays_ray x)
    rw [s.glossy.rays.shade_ray h x] at l u
    rtrop
  seed_distance := by
    obtain ⟨_,c,_,h⟩ := (plays_seed (z:=z)).d_trap plays_mt
    rtrop only [h,s.glossy.rays.seed_distance (ifst c)]
  shadow_distance m t h := by
    obtain ⟨c,c',l,u⟩ := (plays_mt (z:=z)).d_trap (plays_shade m)
    have l₂ := pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) l 2
    have u₂ := pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) u 2
    rtrop only [l₂,u₂,s.glossy.rays.shade_distance m t h (ifst c),
      s.glossy.rays.shade_distance m t h (ifst c')]
