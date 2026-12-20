module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Map

/-!
# Auxiliary operations on packet fans

Reflection along interval embeddings. Products.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM
open Set

variable {L M : Type*} [Lattice L] [Lattice M]
  {lo hi x y : L} {lo' hi' : M} {Λ ι : Type*} {a : ℝ}
  {P : Λ → ℝ → L} {Q : Λ → ℝ → M} {f : L → M}

private theorem pair_map
    (hf : LatMapOn lo hi lo' hi' f)
    (hl : lo ≤ hi) (hp : ∀ g t, P g t ∈ Icc lo hi)
    (hq : ∀ g t, f (P g t) = Q g t)
    (p : FanPair hi a P x y) :
    FanPair hi' a Q (f x) (f y) := by
  obtain ⟨s,t,d,e,hdj,hs,ht,htot,rfl,rfl⟩ := p
  have eq u b : f (packetMeet hi P u b) = packetMeet hi' Q u b := by
    rw [packetMeet, hf.fmeet (right_mem_Icc.mpr hl) (fun _ _ => hp ..), hf.hi]
    exact fmeet_congr fun _ _ => hq ..
  exact ⟨s,t,d,e,hdj,hs,ht,htot,(eq ..).symm,(eq ..).symm⟩

theorem isFan_map_iff (hf : LatMapOn lo hi lo' hi' f)
    (hinj : InjOn f (Icc lo hi)) (hl : lo ≤ hi)
    (hp : ∀ g t, P g t ∈ Icc lo hi)
    (hq : ∀ g t, f (P g t) = Q g t) :
    IsFan lo' hi' a Q ↔ IsFan lo hi a P := by
  refine ⟨fun h => ?_, fun h => h.map hf hq⟩
  have l := left_mem_Icc.mpr hl
  have r := right_mem_Icc.mpr hl
  exact {
    le := hl
    pos := h.pos
    mem := hp
    anti g _ _ le := by
      rw [← hf.le_iff hinj (hp ..) (hp ..), hq, hq]
      exact h.anti g le
    zero g := hinj (hp ..) r (by rw [hq, h.zero, hf.hi])
    full g := hinj (hp ..) l (by rw [hq, h.full, hf.lo])
    compl {x y} p := by
      obtain ⟨hx, hy⟩ : x ∈ Icc lo hi ∧ y ∈ Icc lo hi := by
        obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩ := p
        exact ⟨fmeet_mem_Icc r (fun _ _ => hp ..), fmeet_mem_Icc r (fun _ _ => hp ..)⟩
      have c := h.compl (pair_map hf hl hp hq p)
      exact ⟨hinj (inf_mem_Icc hx hy) l (by rw [hf.inf hx hy, c.inf, hf.lo]),
        hinj (sup_mem_Icc hx hy) r (by rw [hf.sup hx hy, c.sup, hf.hi])⟩
  }

variable {F : ι → Λ → ℝ → L} {G : ι → Λ → ℝ → M} {s : Set ι} {w : ι → ℝ}

theorem isFanFam_map_iff (hf : LatMapOn lo hi lo' hi' f)
    (hinj : InjOn f (Icc lo hi)) (hl : lo ≤ hi)
    (hp : ∀ i ∈ s, ∀ g t, F i g t ∈ Icc lo hi)
    (hq : ∀ i ∈ s, ∀ g t, f (F i g t) = G i g t) :
    IsFanFam lo' hi' s w G ↔ IsFanFam lo hi s w F := by
  refine ⟨fun h => ?_, fun h => h.map hf hq⟩
  have fan {i} (hi : i ∈ s) :=
    (isFan_map_iff hf hinj hl (hp i hi) (hq i hi)).mp (h.fan hi)
  refine ⟨hl, fun hi => fan hi, fun hi hj ne g t => ?_⟩
  rw [← (fan hi).map_stable_iff hf (hq _ hi) hinj (hp _ hj ..), hq _ hj]
  exact h.stable hi hj ne g t

theorem LatMapOn.fst (l h : L × M) : LatMapOn l h l.1 h.1 Prod.fst :=
  .of_global _ (fun _ _ => rfl) (fun _ _ => rfl) ..

theorem LatMapOn.snd (l h : L × M) : LatMapOn l h l.2 h.2 Prod.snd :=
  .of_global _ (fun _ _ => rfl) (fun _ _ => rfl) ..

private theorem pair_mem {x : L} {y : M} (hx : x ∈ Icc lo hi) (hy : y ∈ Icc lo' hi') :
    (x,y) ∈ Icc (lo,lo') (hi,hi') :=
  ⟨⟨hx.1, hy.1⟩, ⟨hx.2, hy.2⟩⟩

private theorem pair_proj (h : IsFan lo hi a P) (k : IsFan lo' hi' a Q)
    {x y : L × M} (p : FanPair (hi,hi') a (fun g t => (P g t, Q g t)) x y) :
    FanPair hi a P x.1 y.1 ∧ FanPair hi' a Q x.2 y.2 := by
  have le : (lo,lo') ≤ (hi,hi') := ⟨h.le, k.le⟩
  have mem g t := pair_mem (h.mem g t) (k.mem g t)
  exact ⟨pair_map (.fst ..) le mem (fun _ _ => rfl) p,
    pair_map (.snd ..) le mem (fun _ _ => rfl) p⟩

theorem IsFan.prod (h : IsFan lo hi a P) (k : IsFan lo' hi' a Q) :
    IsFan (lo,lo') (hi,hi') a (fun g t => (P g t, Q g t)) where
  le := ⟨h.le, k.le⟩
  pos := h.pos
  mem g t := pair_mem (h.mem g t) (k.mem g t)
  anti g _ _ le := ⟨h.anti g le, k.anti g le⟩
  zero g := Prod.ext (h.zero g) (k.zero g)
  full g := Prod.ext (h.full g) (k.full g)
  compl p :=
    let c := h.compl (pair_proj h k p).1
    let d := k.compl (pair_proj h k p).2
    ⟨Prod.ext c.inf d.inf, Prod.ext c.sup d.sup⟩

theorem FanStable.prod (h : IsFan lo hi a P) (k : IsFan lo' hi' a Q)
    {x : L} {y : M} (hx : FanStable lo hi a P x) (hy : FanStable lo' hi' a Q y) :
    FanStable (lo,lo') (hi,hi') a (fun g t => (P g t, Q g t)) (x,y) where
  mem := pair_mem hx.mem hy.mem
  splits p :=
    let c := hx.splits (pair_proj h k p).1
    let d := hy.splits (pair_proj h k p).2
    ⟨⟨c.lower,d.lower⟩, ⟨c.upper,d.upper⟩, Prod.ext c.sup d.sup⟩

theorem IsFanFam.prod (h : IsFanFam lo hi s w F) (k : IsFanFam lo' hi' s w G) :
    IsFanFam (lo,lo') (hi,hi') s w (fun i g t => (F i g t, G i g t)) where
  le := ⟨h.le, k.le⟩
  fan hi := (h.fan hi).prod (k.fan hi)
  stable hi hj ne g t := (h.stable hi hj ne g t).prod (h.fan hi) (k.fan hi) (k.stable hi hj ne g t)

end OAI.NumberTheory.BSD.RADCOM
