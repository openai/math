module
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.TArr

/-! Torsion arrow limit, and operations not involving tensor. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowProofs
open Sheet Filter Topology

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

open TLink

theorem cfst (h : x.Cut F G) (y : L.TLink) :
    (x.plus y).Cut (fun i => ((x.src i).fst (y.src i)).comap (F i))
      ((x.tgt.fst y.tgt).comap G) := by
  simp_rw [← Ob.box_full_right]
  exact h.box (TLink.Cut.full y)

theorem csnd (h : y.Cut F G) (x : L.TLink) :
    (x.plus y).Cut (fun i => ((x.src i).snd (y.src i)).comap (F i))
      ((x.tgt.snd y.tgt).comap G) := by
  simp_rw [← Ob.box_full_left]
  exact (TLink.Cut.full x).box h

theorem mfst (h : (x.plus y).Cut F G) :
    x.Cut (fun i => ((x.src i).fst (y.src i)).map (F i))
      ((x.tgt.fst y.tgt).map G) := by
  obtain ⟨K, k⟩ := CutLaws.total x
    (F := fun i => ((x.src i).fst (y.src i)).map (F i))
    (.of_forall fun i => Arr.map_le_full ..)
  have l := h.le
  have e : K = (x.tgt.fst y.tgt).map G := by
    apply ((Ob.epi_fst x.tgt y.tgt).comap_inj k.le (Arr.map_le_full ..)).mp
    erw [Arr.comap_map, inf_eq_left.mpr l]
    refine (cfst k y).eq_of ((cfst (TLink.Cut.bot x) y).sup h) ?_
    filter_upwards [h.host] with i hi
    erw [Arr.comap_map, inf_eq_left.mpr hi]; rfl
  rwa [← e]

theorem msnd (h : (x.plus y).Cut F G) :
    y.Cut (fun i => ((x.src i).snd (y.src i)).map (F i))
      ((x.tgt.snd y.tgt).map G) := by
  obtain ⟨K, k⟩ := CutLaws.total y
    (F := fun i => ((x.src i).snd (y.src i)).map (F i))
    (.of_forall fun i => Arr.map_le_full ..)
  have l := h.le
  have e : K = (x.tgt.snd y.tgt).map G := by
    apply ((Ob.epi_snd x.tgt y.tgt).comap_inj k.le (Arr.map_le_full ..)).mp
    erw [Arr.comap_map, inf_eq_left.mpr l]
    refine (csnd k x).eq_of ((csnd (TLink.Cut.bot y) x).sup h) ?_
    filter_upwards [h.host] with i hi
    erw [Arr.comap_map, inf_eq_left.mpr hi]; rfl
  rwa [← e]

theorem cinr (h : (x.plus y).Cut F G) :
    y.Cut (fun i => ((x.src i).inr (y.src i)).comap (F i))
      ((x.tgt.inr y.tgt).comap G) := by
  have aux {C : Sheet} (X Y : C.Ob) (Z : C.Cut) :
      (X.inr Y).comap Z = (X.snd Y).map (X.box Y ⊥ Y.full ⊓ Z) := by
    rw [← Ob.im_inr, ← Arr.map_comap, ← Arr.map_comp, Ob.snd_inr, Ob.map_id,
      inf_eq_left.mpr (by wt)]
  simp_rw [aux]
  exact msnd (((TLink.Cut.bot x).box (TLink.Cut.full y)).inf h)

public theorem total (x y : L.TLink) (h : ∀ᶠ i in U, f i :ₒ x.src i ⟶ y.src i) :
    ∃ f', x.Arr y f f' := by
  obtain ⟨G, k⟩ := CutLaws.total (x.plus y) (F := fun i => (f i).graph)
    (h.mono fun _ p => p.graph_le_full)
  have is : x.tgt.IsGraph y.tgt G :=
    ⟨k.le,
      (mfst k).eq_of (TLink.Cut.full x) (h.mono fun _ p => p.isGraph.total),
      (cinr k).eq_of (TLink.Cut.bot y) (h.mono fun _ p => p.isGraph.single)⟩
  obtain ⟨g, on, rfl⟩ := is.exists_arr
  exact ⟨g, h, on, k⟩

public theorem map (u : x.Arr y f f') (h : x.Cut F G) :
    y.Cut (fun i => (f i).map (F i)) (f'.map G) := by
  rw [f'.map_via_graph, u.src, u.tgt]
  refine (msnd (u.graph.inf (cfst h y))).congr ?_
  filter_upwards [u.host] with i p
  rw [(f i).map_via_graph, p.src, p.tgt]

public theorem comap (u : x.Arr y f f') (h : y.Cut F G) :
    x.Cut (fun i => (f i).comap (F i)) (f'.comap G) := by
  rw [f'.comap_via_graph, u.src, u.tgt]
  refine (mfst (u.graph.inf (csnd h x))).congr ?_
  filter_upwards [u.host] with i p
  rw [(f i).comap_via_graph, p.src, p.tgt]

end

/-! Biproduct middle shuffle. -/

section

variable {S : Sheet} (A B C D : S.Ob)

private def sh : S.Arr :=
  (A.fst B ⊞ C.fst D).pair (A.snd B ⊞ C.snd D)

private theorem sh_on : sh A B C D :ₒ (A ⊞ B) ⊞ (C ⊞ D) ⟶ (A ⊞ C) ⊞ (B ⊞ D) := by
  unfold sh; wt

variable {A B C D}

private theorem sh_nat {A' B' C' D' : S.Ob} {a b c d : S.Arr}
    (ha : a :ₒ A ⟶ A') (hb : b :ₒ B ⟶ B') (hc : c :ₒ C ⟶ C') (hd : d :ₒ D ⟶ D') :
    sh A' B' C' D' ⊚ ((a ⊞ b) ⊞ (c ⊞ d)) =
      ((a ⊞ c) ⊞ (b ⊞ d)) ⊚ sh A B C D := by
  unfold sh
  rwₒ [Arr.pair_comp, Arr.plus_pair, Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.fst_plus, Arr.fst_plus, Arr.snd_plus, Arr.snd_plus,
    ha.src, hb.src, hc.src, hd.src]

private theorem sh_graph {a b : S.Arr} (ha : a :ₒ A ⟶ B) (hb : b :ₒ C ⟶ D) :
    (a ⊞ b).graph =
      (sh A B C D).map ((A ⊞ B).box (C ⊞ D) a.graph b.graph) := by
  unfold sh Arr.graph
  rw [← ha.src, ← ha.tgt, ← hb.src, ← hb.tgt]
  have e := Arr.im_plus (a.src.id.pair a) (b.src.id.pair b)
  simp only [Arr.tgt_pair, Ob.tgt_id] at e
  rwₒ [← e, ← Arr.im_comp, Arr.pair_comp, Arr.plus_comp_plus, Arr.plus_comp_plus,
    Arr.fst_comp_pair, Arr.fst_comp_pair, Arr.snd_comp_pair, Arr.snd_comp_pair]
  simp

private theorem comp_graph {a b : S.Arr} (ha : a :ₒ A ⟶ B) (hb : b :ₒ B ⟶ C) :
    (b ⊚ a).graph = (A.id ⊞ b).map a.graph := by
  rwₒ [Arr.graph, Arr.graph, ← Arr.im_comp, Arr.plus_pair, Arr.id_comp, Arr.src_comp]

end

section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}

variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}

variable [∀ i, (W i).Strict] [V.Strict]

private theorem arrSh (x y z w : L.TLink) :
    ((x.plus y).plus (z.plus w)).Arr ((x.plus z).plus (y.plus w))
      (fun i => sh (x.src i) (y.src i) (z.src i) (w.src i))
      (sh x.tgt y.tgt z.tgt w.tgt) := by
  have m :=
    ((BLink.Arr.fst x.num y.num).plus (BLink.Arr.fst z.num w.num)).pair
      ((BLink.Arr.snd x.num y.num).plus (BLink.Arr.snd z.num w.num))
  refine TLink.Arr.square m ?_ (sh_on ..)
    (sh_nat x.q_on y.q_on z.q_on w.q_on)
  filter_upwards [x.p_on, y.p_on, z.p_on, w.p_on] with i a b c d
  exact ⟨sh_on .., sh_nat a b c d⟩

public theorem plus (u : x.Arr y f f') (v : x'.Arr y' g g') :
    (x.plus x').Arr (y.plus y') (fun i => f i ⊞ g i) (f' ⊞ g') where
  host := (u.host.and v.host).mono fun _ p => p.1.plus p.2
  on := u.on.plus v.on
  graph := by
    rw [sh_graph u.on v.on]
    exact (map (arrSh x y x' y') (u.graph.box v.graph)).congr
      ((u.host.and v.host).mono fun _ p => (sh_graph p.1 p.2).symm)

public theorem comp (v : y.Arr z g g') (u : x.Arr y f f') :
    x.Arr z (fun i => g i ⊚ f i) (g' ⊚ f') where
  host := (v.host.and u.host).mono fun _ p => p.1.comp p.2
  on := v.on.comp u.on
  graph := by
    rw [comp_graph u.on v.on]
    exact (map (plus (TLink.Arr.id x) v) u.graph).congr
      ((u.host.and v.host).mono fun _ p => (comp_graph p.1 p.2).symm)

end
end OAI.NumberTheory.BSD.RADCOM.Coh.Ultra.ArrowProofs
