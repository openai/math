module

public import OAI.Geometry.PlaneColoring.Regal.ProjectionRules

/-!
# Sectors and through tangent hulls
-/

open OAI.Tactic

public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

variable {H : Cover} {x : ℂ} {a b : Color} {s : Pipes.Score H}
variable {θ φ : ℝ} {t k : Bool} {l : Lot} (f : Frame H l) {d : D}

lemma start_hull (S : H.Sectors x) (i : ℤ) :
    H.ThroughHull x (S.color i) (S.angle i) :=
  S.inHull i _ ⟨le_rfl,(sector_lt S i).le⟩

lemma end_hull (S : H.Sectors x) (i : ℤ) :
    H.ThroughHull x (S.color i) (S.angle (i+1)) :=
  S.inHull i _ ⟨(sector_lt S i).le,le_rfl⟩

lemma Tan.rim (h : Tan s x θ t a) : H.Crown x ∧ H.Hull x a (θ + 3/2) := by
  obtain ⟨hx,i,rfl,h⟩ := h
  exact ⟨hx,((s.sectors x hx).inHull _ _ (Touch.limit h)).hull⟩

lemma Shine.through (h : Shine s x θ t k a) : ∃ z, Lit z θ t ∧ H.ThroughTangent x a z := by
  obtain ⟨hx,i,rfl,h⟩ := h
  let S := s.sectors x hx
  obtain ⟨l',r,L,R,hl,hr,short⟩ :
      H.ThroughHull x (S.color i) (S.angle (if k then i+1 else i)) := by
    cases k; exact start_hull S i; exact end_hull S i
  have h' : Lit l' θ t ∨ Lit r θ t := by
    apply lit_endpoint short
    filter_upwards [h] using fun _ pos => ⟨_,⟨hl,hr⟩,pos⟩
  exact h'.elim (fun lit => ⟨_,lit,L⟩) (fun lit => ⟨_,lit,R⟩)

lemma shine_fuzzy (hd : d.ok l) (h : Shine s x (f.angle d) t k a) :
    f.InFuzzy d.opp t (H.ThroughTangent x a) := by
  rw [f.inFuzzy_iff hd.opp (fun _ _ e t => t.congr e)]
  obtain ⟨z,hz,ht⟩ := h.through
  refine ⟨z,?_,ht⟩
  filter_upwards [hz] with ε h
  rwa [ray_shift_neg (f.ray_angle_opp hd),inner_neg_right,neg_neg_iff_pos]

lemma rim_mem (h : H.Hull x a θ) : a ∈ H.M x := by
  obtain ⟨_,_,t,-⟩ := h
  exact t.mem

lemma rim_inners (hd : d.ok l) (h : H.Hull x a (f.angle d + 3/2))
    (n : ¬ f.InBin d.even (H.Tangent x a)) :
    f.InInner d.even (H.Tangent x a) ∧ f.InInner d.opp.even (H.Tangent x a) := by
  rw [Frame.inBin_even] at n
  obtain ⟨u,v,U,V,hu,hv,short⟩ := h
  have u_lt := hu.lt_of_ne (by rintro rfl; contradiction)
  have v_gt := hv.lt_of_ne (by rintro rfl; contradiction)
  rw [f.inInner_iff hd (fun _ _ e t => t.congr e),
      f.inInner_iff hd.opp (fun _ _ e t => t.congr e)]
  refine ⟨⟨v,after_neg rfl v_gt (by linarith),V⟩, u, ?_, U⟩
  rw [f.ray_angle_opp hd,inner_neg_right,neg_neg_iff_pos]
  exact before_pos rfl (by linarith) u_lt

lemma rim_straddle (hd : d.ok l) (hp : H.Pointed x a)
    (h : f.InInner d.even (H.Tangent x a)) (k : f.InInner d.opp.even (H.Tangent x a)) :
    H.Hull x a (f.angle d + 3/2) ∨ H.Hull x a (f.angle d.opp + 3/2) := by
  obtain ⟨r,s,-,-,-,-,bounds⟩ := hp.hull_bounds
  rw [f.inInner_iff hd (fun _ _ e t => t.congr e)] at h
  rw [f.inInner_iff hd.opp (fun _ _ e t => t.congr e)] at k
  obtain ⟨_,neg,ht⟩ := h
  obtain ⟨_,pos,ht'⟩ := k
  obtain ⟨v,hv,e⟩ := (bounds _).mp ht.hull
  obtain ⟨u,hu,e'⟩ := (bounds _).mp ht'.hull
  rw [← e] at neg
  rw [← e'] at pos
  have pos' : 0 < ⟪ray u, ray (f.angle d)⟫_ℝ := by
    rwa [f.ray_angle_opp hd,inner_neg_right,neg_neg_iff_pos] at pos
  rcases lt_trichotomy u v with h|rfl|h
  · obtain ⟨z,⟨hz,kz⟩,ez⟩ := crossing h pos' neg
    exact .inl ((bounds _).mpr ⟨z,⟨hu.1.trans hz.le,kz.le.trans hv.2⟩,ez⟩)
  · exact (neg.asymm pos').elim
  · obtain ⟨z,⟨hz,kz⟩,ez⟩ := crossing h (by rwa [f.ray_angle_opp hd,inner_neg_right,neg_pos]) pos
    exact .inr ((bounds _).mpr ⟨z,⟨hv.1.trans hz.le,kz.le.trans hu.2⟩,ez⟩)

variable [H.Good] [H.HasParity]

lemma rim_opp (hc : H.Crown x) (opp : ray φ = -ray θ)
    (h : H.Hull x a (θ + 3/2)) (k : H.Hull x a (φ + 3/2)) : False :=
  (hc.pointed (rim_mem h)).short k h (by rw [ray_add,opp,neg_mul,← ray_add])

lemma rim_apart (ab : a ≠ b) (lettr : H.Letter x {a,b}) (hc : H.Crown x)
    (h : H.Hull x a θ) (k : H.Hull x b θ) : False := by
  have block : H.Blocker x {a,b} := ⟨lettr,by simp [ab]⟩
  exact block.hull_disjoint (hc.solid (rim_mem h)).through (hc.solid (rim_mem k)).through h k

lemma sector_exclude (S : H.Sectors x) (i : ℤ) (h : φ ∈ interiorArc S i)
    (orth : ⟪ray φ, ray θ⟫_ℝ = 0) : S.color i ∉ H.M (x + ray θ) := by
  intro ha
  have hc : H.Contact x (x + ray θ) (S.color i) := ⟨dist_add_ray ..,S.mem i,ha⟩
  rcases S.crown.signed hc with n|p
  · have l := n.dot (start_hull S i)
    have r := n.dot (end_hull S i)
    rw [add_sub_cancel_left] at l r
    have := (Cover.dot_short (norm_ray θ) h.1.le h.2.le (S.short i) l r).2 h.1 h.2
    exact this.ne orth.symm
  · have l := p.dot (start_hull S i)
    have r := p.dot (end_hull S i)
    rw [add_sub_cancel_left,← neg_nonneg,← inner_neg_right] at l r
    have := (Cover.dot_short (by simp) h.1.le h.2.le (S.short i) l r).2 h.1 h.2
    rw [inner_neg_right,neg_pos] at this
    exact this.ne orth

lemma Tan.no_rail (h : Tan s x θ t a) :
    ¬ ∃ q, Cluster H x θ t q ∧ a ∈ q := by
  obtain ⟨hc,i,rfl,h⟩ := h
  rintro ⟨q,c,mem⟩
  obtain ⟨ε,r,u⟩ := (c.and_eventually h).exists
  exact sector_exclude _ i u (inner_ray_quarter _) (by rwa [r.eq])

lemma Tan.no_opp_rail (h : Tan s x θ t a) (opp : ray φ = -ray θ) :
    ¬ ∃ q, Cluster H x φ t q ∧ a ∈ q := by
  obtain ⟨hc,i,rfl,h⟩ := h
  rintro ⟨q,c,mem⟩
  obtain ⟨ε,r,u⟩ := (c.and_eventually h).exists
  refine sector_exclude _ i u ?_ (r.eq.symm ▸ mem)
  rw [ray_shift_neg opp,inner_neg_right,inner_ray_quarter,neg_zero]

namespace Plan
open MeshFacts
variable (p : Plan) (s : Pipes.Score H)

lemma fan_frame : (p.fan s).frame = p.frame s := rfl

lemma light_rules : LightRules (p.light s) := by
  constructor
  case prev => exact p.shade_rules s
  all_goals
    dsimp only [Stage.Rigid,Stage.All,light,shade,nodes,obs,Model.sig,Model.view,Model.rail,
      fan_point,fan_frame,frame_angle]
  case rigid_rim => intro v d a hv hd i j; rw [point_eq i j hv,angle_eq i j hd]
  case shine_fuzzy => exact fun _ _ _ _ _ hd i => shine_fuzzy (p.frame s i) hd
  case tan_not_rail => exact fun _ _ _ _ _ h => h.no_rail
  case tan_not_opp_rail =>
    exact fun _ _ _ _ hd i h => h.no_opp_rail ((p.frame s i).ray_angle_opp hd)
  case rim_seat => exact fun _ _ _ _ h => ⟨h.1,rim_mem h.2⟩
  case rim_y =>
    intro v d a i hc h
    exact ⟨hc, ((p.frame s i).inBin_even.mp h).hull⟩
  case rim_tan => exact fun _ _ _ _ _ h => h.rim
  case rim_opp =>
    exact fun _ _ _ hd i h k => rim_opp h.1 ((p.frame s i).ray_angle_opp hd) h.2 k.2
  case rim_apart =>
    intro v d a b pair i g h k
    rw [pair.pair_eq] at g
    exact rim_apart pair.ne g h.1 h.2 k.2
  case rim_inner => exact fun _ _ _ hd i h n => (rim_inners (p.frame s i) hd h.2 n).1
  case rim_inner_opp => exact fun _ _ _ hd i h n => (rim_inners (p.frame s i) hd h.2 n).2
  case rim_straddle =>
    rintro v d a hd i ⟨hc,ha⟩ h k
    exact (rim_straddle (p.frame s i) hd (hc.pointed ha) h k).imp (And.intro hc) (And.intro hc)

end Plan
end OAI.Geometry.PlaneColoring.Regal
