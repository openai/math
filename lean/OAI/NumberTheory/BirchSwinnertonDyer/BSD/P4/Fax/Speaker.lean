module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Tempo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Relay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Unspool
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax.Audio

/-!
# Transfer from unary drum
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
open _root_.CategoryTheory CategoryTheory SharedCat Log P2
open Bead (Scroll)

lemma prom_beats {T : Type*} [Ring T] {L : Plot T} [L.HasPoints]
    {I : Type} {b : Budget I} {U : I → Subring T} {V : ℕ → Subring T}
    {X Y : VP L b U} (i : I) {le : (b.comp (fun _ => i)).Le pace}
    {h : ∀ k, U i ≤ V k}
    (f : (VP.pull _ le h).obj X ⟶ (VP.pull _ le h).obj Y) :
    Prom L (U := X.raw i) (V := Y.raw i) f.raw := by
  obtain ⟨p,hp⟩ := X.has
  obtain ⟨u,hu⟩ := Y.has
  have k : Prom L (fun j => (p i).p ≫ f.raw j ≫ (u i).i) :=
    f.good (X.license_pull hp _ le) (Y.license_pull hu _ le)
  exact ((prom_const _ (p i).i).comp (k.comp (prom_const _ (u i).p))).eq fun _ => by simp

variable {C : Context} (x : C.model.axes)

abbrev solo : Scroll C :=
  ⟨Unit,Budget.basic 0,fun _ => x,Budget.light_basic _⟩

local instance : Airy (drum x).W := ⟨(drum x).light⟩

abbrev cadence : (solo x).W.Step (drum x).W where
  e := .refl _
  r _ := ()
  sub _ := ⟨Set.Subset.rfl,fun _ => rfl⟩
  linLe := (drum x).light.linLe_iff.mpr (.const _ ((solo x).W.b.u ()))

lemma cadence_tm : (cadence x).tm (bench (solo x)) = bench (drum x) :=
  (cadence x).tm_base

variable {x} (m : Msg) (l : Cut ℝ) (d : ℕ) (q : Nat.Primes)

abbrev accented (x : C.model.axes) (t : (drum x).W.T) :=
  ∃ g, ((wire (drum x).W).rig t 1).Lift
      ((m.line () l).rig t (m.word () 0)) g ∧
    ∃ (H : ℕ), H ≠ 0 ∧ ∃ s, Mint C.R s ∧ (∀ i, q.val.Coprime (s i)) ∧
      ∀ i, g (beat x q i) = (s i * H) • m.fax () l t 0 d (beat x q i)

variable {m l d q}

lemma Tempo.accented (h : Tempo x m l d q) :
    accented m l d q x ((cadence x).tm (bench (solo x))) := by
  rw [cadence_tm]
  exact h

lemma seed_tempo (t : Tempo x m l d q) (h : m.Loaded l 0 d)
    (r : Addr ((wire (solo x).W).rig (bench (solo x)) 1))
    (a : Addr ((m.line (W := (solo x).W) () l).rig (bench (solo x)) (m.word () 0))) :
    Seed (physical ((solo x).W.B ()).s) q
      (r.signal a () (m.fax (W := (solo x).W) () l (bench (solo x)) 0 d)) := by
  let r' := r.relay (cadence x) (Msg.wire_step (cadence x))
  let a' := a.relay (cadence x) (m.address_step (cadence x) () l 0)
  obtain ⟨g,hg,H,nz,s,hs,cop,e⟩ := t.accented
  obtain ⟨f,v⟩ := (Addr.lift_iff r' a' g).mp hg

  refine Seed.unscale nz (seed_rapid (P3.Viewport.Synced.nsmul (Msg.coherent_fax _ _ h r a () q) H)
    hs cop (u := f.raw) (prom_beats (X := r.vp) (Y := a.vp) ()
      (le := (cadence x).linLe.le) (h := by intro; exact le_rfl) f)
    f.over (fun i => ?_))
  have w := congrFun (congrFun (Msg.signal_step (cadence x) () h r a i) q) (2 ^ i)
  refine (r'.signal_multiple a' (beat x q i) (v _) _ (e i)).trans ?_
  rw [mul_smul]
  exact congrArg (s i • H • ·) w.symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fax
