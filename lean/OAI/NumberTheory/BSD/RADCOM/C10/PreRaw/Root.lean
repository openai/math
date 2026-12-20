module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Flatten
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Presentation
public import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.Spectates
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.LinkTen
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow

/-!
# Powered presentation

Coherence over slot and coefficient powers. Includes spectator integrality
on a root power of an amplification.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Pr
open Finset C11.Word Sheet Arr Ob
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {N G : Sheet} {Φ : N.Map G} {M : G.Ob}
    {C : Type} [Fintype C] [G.Tensor]

def power (s : G.Slice) (I : Type) [Fintype I] : G.Slice :=
  ⟨s.host.word I, s.mid.word I, s.obj.word I,
    univ.ten (fun _ : I => s.i), univ.ten (fun _ : I => s.p)⟩

def root [N.Tensor] [Φ.Sym] (p : Pr Φ M C) (I : Type) [Fintype I] :
    Pr Φ M (I × C) :=
  ⟨univ.ten (fun _ : I => p.y), (power p.s I).postHost (wrap M C I p.y.tgt).inv⟩

variable {s t : G.Slice}

omit [G.Tensor] in
private theorem flip {a b f g : G.Arr} (ha : a.Iso) (hb : b.Iso)
    (hf : f.tgt = a.src) (hg : g.src = b.tgt) (e : a ⊚ f = g ⊚ b) :
    a.inv ⊚ g = f ⊚ b.inv := by
  rw [← id_comp hf, ← ha.inv_comp, comp_assoc _ a, e, comp_assoc, comp_assoc, hb.comp_inv,
    comp_id hg]

omit [G.Tensor] in
private theorem mk_shuttle {a b m : G.Arr} (h : s.Valid) (k : t.Valid)
    (ha : a :ₒ s.host ⟶ t.host) (hb : b :ₒ s.obj ⟶ t.obj) (hm : m :ₒ s.mid ⟶ t.mid)
    (ia : a.Iso) (ib : b.Iso) (im : m.Iso)
    (l : a ⊚ s.i = t.i ⊚ m) (r : b ⊚ s.p = t.p ⊚ m) : Shuttle s t a b :=
  ⟨⟨h,k,ha,hb,m,hm,l,r⟩, ia, ib, k,h, by wt, by wt, m.inv, by wt,
    flip ia im (by wt) (by wt) l, flip ib im (by wt) (by wt) r⟩

theorem power_unary (s : G.Slice) : power s Unit = s := by
  unfold power
  rw [word_unary, word_unary, word_unary, ten_univ_unique _ (), ten_univ_unique _ ()]

variable [G.Biexact]

private theorem valid_power (h : s.Valid) : (power s I).Valid := by
  unfold power
  constructor <;> dsimp only <;> wt

private theorem power_rename (h : s.Valid) (e : J ≃ I) :
    Shuttle (power s I) (power s J) (s.host.wordRename e) (s.obj.wordRename e) := by
  unfold wordRename
  apply mk_shuttle (valid_power h) (valid_power h)
    (reTen_on ..) (reTen_on ..) (reTen_on (fun _ => s.mid) e) (by wt) (by wt) (by wt)
    (reTen_nat_on e fun _ => h.i) (reTen_nat_on e fun _ => h.p)

private theorem power_split (h : s.Valid) (e : J ⊕ K ≃ I) :
    Shuttle (power s I) (power s J * power s K)
      (s.host.wordSplit e) (s.obj.wordSplit e) := by
  unfold wordSplit
  apply mk_shuttle (valid_power h) ((valid_power h).mul (valid_power h))
    (splitTen_on ..) (splitTen_on ..) (splitTen_on (fun _ => s.mid) e) (by wt) (by wt) (by wt)
    (splitTen_nat_on e fun _ => h.i) (splitTen_nat_on e fun _ => h.p)

private theorem power_unzip (h : s.Valid) (k : t.Valid) :
    Shuttle (power (s*t) I) (power s I * power t I)
      (unzipTen univ (fun _ : I => s.host) (fun _ => t.host))
      (unzipTen univ (fun _ : I => s.obj) (fun _ => t.obj)) :=
  mk_shuttle (valid_power (h.mul k)) ((valid_power h).mul (valid_power k))
    (unzipTen_on ..) (unzipTen_on ..)
    (unzipTen_on univ (fun _ : I => s.mid) (fun _ => t.mid)) (by wt) (by wt) (by wt)
    (unzipTen_nat_on (fun _ _ => h.i) (fun _ _ => k.i))
    (unzipTen_nat_on (fun _ _ => h.p) (fun _ _ => k.p))

variable [N.Tensor] [Φ.Sym] {p : Pr Φ M C} {X : G.Ob}

private abbrev pw (z : Φ.Link) (I : Type) [Fintype I] : Φ.Link := univ.ten (fun _ : I => z)

omit [G.Biexact] in
@[wt] theorem tgt_root (p : Pr Φ M C) : (p.root I).y.tgt = p.y.tgt.word I :=
  Map.Link.tgt_ten ..

private theorem Good.root_shuttle (h : p.Good) (I : Type) [Fintype I] :
    Shuttle (p.root I).s (power p.s I) (wrap M C I p.y.tgt) (power p.s I).obj.id :=
  hostShuttle (valid_power h.slice) (by wt)
    (by rw [tgt_wrap, ← h.host]; rfl)

theorem Good.root (h : p.Good) (I : Type) [Fintype I] : (p.root I).Good := by
  have k := (h.root_shuttle I).hom
  refine ⟨k.src, ?_⟩
  rw [← k.arr.src, src_wrap, tgt_root]

theorem On.root (h : p.On X) (I : Type) [Fintype I] : (p.root I).On (X.word I) :=
  ⟨h.toGood.root I, congrArg (·.word I) h.obj⟩

omit [G.Biexact] in
theorem root_unary (p : Pr Φ M C) :
    p.root Unit = p.rename (unaryCoord C) := by
  rw [root, ten_univ_unique _ (), power_unary, wrap_unary]
  rfl

theorem On.root_rename (h : p.On X) (e : J ≃ I) :
    (p.root I).Isom ((p.root J).rename (renameCoord e C)) (X.wordRename e) := by
  have H := (h.toGood.root_shuttle J).comp
    ((h.toGood.root J).rename_shuttle (renameCoord e C))
  change Shuttle _ _ _ (_ ⊚ (power p.s J).obj.id) at H
  rw [comp_id (by wt), tgt_root] at H
  refine isom_of_shuttle
    (show p.y.src.wordRename e :ₒ (pw p.y I).src ⟶ (pw p.y J).src by
      unfold wordRename pw; wt)
    (by unfold wordRename; wt) ?_
  have eq : (pw p.y I).arr (pw p.y J) (p.y.src.wordRename e) = p.y.tgt.wordRename e :=
    Map.Link.arr_reTen (fun _ => p.y) e
  change Shuttle _ _ (M.withCoeff _ ((pw p.y I).arr (pw p.y J) _)) _
  rw [eq, ← h.obj]
  refine (h.toGood.root_shuttle I).transfer H (power_rename h.slice e)
    (by unfold wordRename; wt) ?_
  rw [comp_assoc, h.host, wrap_rename]

theorem On.root_split (h : p.On X) (e : J ⊕ K ≃ I) :
    (p.root I).Isom ((p.root J).mix (p.root K) (splitCoord e C)) (X.wordSplit e) := by
  have H := ((h.toGood.root_shuttle J).mul (h.toGood.root_shuttle K)).comp
    ((h.toGood.root J).mix_shuttle (h.toGood.root K) (splitCoord e C))
  rw [← id_mul] at H
  change Shuttle _ _ _ ((power p.s J * power p.s K).obj.id ⊚
    (power p.s J * power p.s K).obj.id) at H
  rw [comp_id (by wt), tgt_root, tgt_root] at H
  refine isom_of_shuttle
    (show p.y.src.wordSplit e :ₒ (pw p.y I).src ⟶ (pw p.y J * pw p.y K).src by
      unfold wordSplit pw; wt)
    (by unfold wordSplit; wt) ?_
  have eq : (pw p.y I).arr (pw p.y J * pw p.y K) (p.y.src.wordSplit e) =
      p.y.tgt.wordSplit e := Map.Link.arr_splitTen (fun _ => p.y) e
  change Shuttle _ _ (M.withCoeff _ ((pw p.y I).arr (pw p.y J * pw p.y K) _)) _
  rw [eq, ← h.obj]
  refine (h.toGood.root_shuttle I).transfer H (power_split h.slice e)
    (by unfold wordSplit; wt) ?_
  rw [comp_assoc, h.host, wrap_split]

attribute [local wt] letter_def

private theorem root_amp (h : p.On X) (z : Φ.Link) :
    ((p.amp z).root I).Isom ((p.root I).amp (pw z I))
      (unzipTen univ (fun _ : I => X) (fun _ => z.tgt)) := by
  have i : Shuttle (power z.tgt.whole I) (power z.tgt.whole I)
      (z.tgt.word I).id (power z.tgt.whole I).obj.id := by
    have v := (valid_power (I := I) z.tgt.valid_whole).over_id
    exact ⟨v, by wt, by wt, by rw [inv_id, inv_id]; exact v⟩
  have H := (h.toGood.root_shuttle I).mul i
  rw [← id_mul] at H
  have E : ((p.root I).amp (pw z I)).s = (p.root I).s * power z.tgt.whole I := by
    change _ * (pw z I).tgt.whole = _
    rw [pw, Map.Link.tgt_ten, power, whole, id_ten]
    rfl
  rw [← E] at H
  refine isom_of_shuttle
    (show unzipTen univ (fun _ : I => p.y.src) (fun _ => z.src) :ₒ
      (pw (p.y * z) I).src ⟶ (pw p.y I * pw z I).src by unfold pw; wt)
    (by wt) ?_
  have eq := Map.Link.arr_unzipTen (fun _ : I => p.y) (fun _ => z) univ
  change Shuttle _ _ (M.withCoeff _ ((pw (p.y * z) I).arr (pw p.y I * pw z I) _)) _
  rw [eq, ← h.obj]
  refine ((h.toGood.amp z).root_shuttle I).transfer H
    (power_unzip h.slice z.tgt.valid_whole) (by wt) ?_
  rw [h.host]
  exact (wrap_unzip ..).symm

theorem On.spectate (h : p.On X) (z : Φ.Link) {a : N.Arr}
    (ha : a :ₒ z.src.word I ⟶ z.src.word I) :
    ((p.amp z).root I).Arrow ((p.amp z).root I) (C11.spectatorArr X z I a) := by
  have i := root_amp (I := I) h z
  exact i.inv.comp (((h.root I).id.amp (pw z I) (pw z I) (b := a)
    (by rw [pw, Map.Link.src_ten]; exact ha)).comp i.hom)

end OAI.NumberTheory.BSD.RADCOM.C10.Pr
