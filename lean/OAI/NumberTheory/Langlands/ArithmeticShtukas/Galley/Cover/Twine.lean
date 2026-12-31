module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Splice
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Swab
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Mainsail
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Pass across the structural isomorphisms
-/

@[expose] public noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open Filter _root_.CategoryTheory
open LatticeModifications Supply PIT Emission Probe DG
open scoped Ac
open Brine SSP

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {I J : Type}
    {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
    {x : Brine K S U} {y : Brine K S V}

variable {g : Gate x.W y.W} {z : Bow x} {w : Bow y} {b : U.Branch V}

namespace Cover

variable {X Y Z : x.Spool} {X' Y' Z' X'' Y'' : y.Spool}

theorem delta_zip (a : Cover g X X') (a' : Cover g X X'')
    (d : Cover g Y Y') (d' : Cover g Y Y'') :
    (a.zip d).pass (a'.zip d') (aid _) =
      y.Ws.A.map (a.pass a' (aid _)) (d.pass d' (aid _)) := by
  unfold Active.map
  rw [← a.pass_wr a' d, ← d.pass_wl d' a', ← pass_seq, Active.wr_aid, Active.wl_aid,
    Mor.aid_seq]

theorem adjust (a : Cover g X X') (d : Cover g Y Y')
    (a' : Cover g X X'') (d' : Cover g Y Y'')
    {f : x.Ws.arr X Y} {h : y.Ws.arr X' Y'} {h' : y.Ws.arr X'' Y''}
    (e : a.pass d f = h)
    (k : a.pass a' (aid _) ≫ₐ h' = h ≫ₐ d.pass d' (aid _)) :
    a'.pass d' f = h' := by
  have q : (a.pass a' (aid _)).IsIso := by rw [pass_ratio]; exact (a.ratio a').hom_isIso
  apply q.cancel_left.mp
  rw [k, ← e, ← pass_seq, ← pass_seq, Mor.aid_seq, Mor.seq_aid]

variable [CertLaw] (H : Flight z w b g)
include H

theorem pass_assoc (a : Cover g X X') (d : Cover g Y Y') (e : Cover g Z Z') :
    ((a.zip d).zip e).pass (a.zip (d.zip e)) (x.Ws.F.map (tAssoc ..).hom) =
      y.Ws.F.map (tAssoc ..).hom := by
  obtain ⟨_, a₀, p, hp⟩ := H.exists_cross X
  obtain ⟨_, d₀, q, hq⟩ := H.exists_cross Y
  obtain ⟨_, e₀, r, hr⟩ := H.exists_cross Z
  refine adjust _ _ _ _ (((hp.zip hq).zip hr).pass (hp.zip (hq.zip hr))
    (p.assoc q r) (shows_assoc rfl rfl rfl) (shows_assoc rfl rfl rfl)) ?_
  simp only [delta_zip]
  exact y.Ws.A.map_assoc ..

theorem pass_braid (a : Cover g X X') (d : Cover g Y Y') :
    (a.zip d).pass (d.zip a) (x.Ws.F.map (tBraid ..).hom) =
      y.Ws.F.map (tBraid ..).hom := by
  obtain ⟨_, a₀, p, hp⟩ := H.exists_cross X
  obtain ⟨_, d₀, q, hq⟩ := H.exists_cross Y
  refine adjust _ _ _ _ ((hp.zip hq).pass (hq.zip hp)
    (p.braid q) (shows_wire (tBraid ..).hom) (shows_wire (tBraid ..).hom)) ?_
  rw [delta_zip, delta_zip]
  exact ((a₀.free_pass a).commute_all _).braid

theorem pass_swab (a : Cover g X X') (d : Cover g Y Y') (e : Cover g Z Z') :
    ((a.zip d).zip e).pass (d.zip (a.zip e)) (x.Ws.F.map (swab ..).hom) =
      y.Ws.F.map (swab ..).hom := by
  rw [swab_hom, swab_hom, AF.map_seq, AF.map_seq, ← x.Ws.A.wr_passive, ← y.Ws.A.wr_passive,
    pass_seq _ ((d.zip a).zip e), pass_wr, pass_braid H, pass_assoc H]

theorem pass_lunit (a : Cover g X X') :
    ((unit g).zip a).pass a (x.Ws.F.map (tLUnit _).hom) =
      y.Ws.F.map (tLUnit _).hom := by
  obtain ⟨_, a₀, p, hp⟩ := H.exists_cross X
  refine adjust _ _ _ _ ((H.cert_unit.zip hp).pass hp p.lunit
    (shows_wire (tLUnit _).hom) (shows_wire (tLUnit _).hom)) ?_
  rw [delta_zip, pass_aid, Active.aid_map, Active.wl_unit]

theorem pass_runit (a : Cover g X X') :
    (a.zip (unit g)).pass a (x.Ws.F.map (tRUnit _).hom) =
      y.Ws.F.map (tRUnit _).hom := by
  obtain ⟨_, a₀, p, hp⟩ := H.exists_cross X
  refine adjust _ _ _ _ ((hp.zip H.cert_unit).pass hp p.runit
    (shows_wire (tRUnit _).hom) (shows_wire (tRUnit _).hom)) ?_
  rw [delta_zip, pass_aid, Active.map_aid, Active.wr_unit]

end Cover
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
